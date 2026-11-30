// cuda_sheaf_swarm.cu — CSE-Mahlo Pillar 1: Batched Cellular Sheaf-Hodge Diffusion,
// Candogan Game-Hodge Curl Tax (alpha_c = 1/3), and SOC Homeostatic Criticality Kernel
// Dual-backend: compiles with `nvcc -O3` (Blackwell sm_120 / Hopper / Ada / Ampere)
// or `g++ -O3 -fopenmp -x c++` (multi-core CPU fallback).

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

#ifdef __CUDACC__
#include <cuda_runtime.h>
#define HD_DEV __host__ __device__
#else
#define HD_DEV
#endif

struct SwarmCellResult {
  float alpha;
  float gain_k;
  float untaxed_osc;
  float curl_taxed_osc;
  float sheaf_disagreement;
  float soc_pinned_avalanche;
};

HD_DEV inline uint32_t lcg_step(uint32_t &state) {
  state = state * 1664525u + 1013904223u;
  return state;
}

HD_DEV inline void simulate_single_cell(
    int cell_idx,
    int grid_n,
    int replicas,
    int n_agents,
    int steps,
    SwarmCellResult *out) {
  int gx = cell_idx / grid_n;
  int gy = cell_idx % grid_n;
  float alpha = (grid_n > 1) ? (float)gx / (float)(grid_n - 1) : 0.5f;
  float gain_k = 1.0f + 19.0f * ((grid_n > 1) ? (float)gy / (float)(grid_n - 1) : 0.5f);

  float osc_untaxed_acc = 0.0f;
  float osc_taxed_acc = 0.0f;
  float disagree_acc = 0.0f;
  float soc_av_acc = 0.0f;

  // Exact Batch 22 T649 coupled potential + harmonic C4 game flow payoffs:
  // Potential component weight = (1 - alpha), Harmonic Red-Queen curl weight = alpha.
  // Theoretical critical point: 2*(1 - alpha) = 4*alpha  <=>  alpha_c = 1/3!
  float pot_edge = 2.0f * (1.0f - alpha);
  float harm_curl = 4.0f * alpha;

  for (int rep = 0; rep < replicas; ++rep) {
    uint32_t rng = 220664u ^ (uint32_t)(cell_idx * 7919 + rep * 104729 + 17);

    // 1. Game-Hodge C4 Best-Response + Logit/Replicator Coupled Swarm Dynamics (Untaxed vs Curl-Taxed)
    int state_u = (int)(lcg_step(rng) & 3u);
    int state_t = state_u;
    int flips_u = 0;
    int flips_t = 0;

    // 4-cycle edge flow u(0)->(1)->(2)->(3)->(0):
    // w_coord = [+2, +2, -2, +2]*(1-alpha), w_cyc = [+4, +4, +4, -4]*alpha
    // Note edge 3 is oriented (0 -> 3) in T648, so around cycle 0->1->2->3->0:
    // transitions 0->1: +pot +harm, 1->2: +pot +harm, 2->3: -pot +harm, 3->0: -pot +harm
    float d_u[4] = {
        pot_edge + harm_curl,
        pot_edge + harm_curl,
        -pot_edge + harm_curl,
        -pot_edge + harm_curl};
    // Exact Cohomological Curl Tax (T650): tau = omega_harm cancels harm_curl!
    float d_t[4] = {pot_edge, pot_edge, -pot_edge, -pot_edge};

    for (int s = 0; s < steps; ++s) {
      // Untaxed step (with slight thermal tremor 0.02 to probe basin stability)
      int next_cand_u = (state_u + 1) & 3;
      int prev_cand_u = (state_u + 3) & 3;
      float adv_fwd_u = d_u[state_u];
      float adv_bwd_u = -d_u[prev_cand_u];
      float noise_u = ((float)(lcg_step(rng) & 1023u) / 1023.0f - 0.5f) * 0.08f;
      int ns_u = state_u;
      if (adv_fwd_u + noise_u > 0.0f && adv_fwd_u >= adv_bwd_u) {
        ns_u = next_cand_u;
      } else if (adv_bwd_u - noise_u > 0.0f) {
        ns_u = prev_cand_u;
      }
      if (ns_u != state_u && s >= steps / 2) {
        flips_u++;
      }
      state_u = ns_u;

      // Curl-taxed step (tau = omega_harm subtracted)
      int next_cand_t = (state_t + 1) & 3;
      int prev_cand_t = (state_t + 3) & 3;
      float adv_fwd_t = d_t[state_t];
      float adv_bwd_t = -d_t[prev_cand_t];
      float noise_t = ((float)(lcg_step(rng) & 1023u) / 1023.0f - 0.5f) * 0.08f;
      int ns_t = state_t;
      if (adv_fwd_t + noise_t > 0.0f && adv_fwd_t >= adv_bwd_t) {
        ns_t = next_cand_t;
      } else if (adv_bwd_t - noise_t > 0.0f) {
        ns_t = prev_cand_t;
      }
      if (ns_t != state_t && s >= steps / 2) {
        flips_t++;
      }
      state_t = ns_t;
    }
    int half_steps = (steps - steps / 2);
    osc_untaxed_acc += (float)flips_u / (float)(half_steps > 0 ? half_steps : 1);
    osc_taxed_acc += (float)flips_t / (float)(half_steps > 0 ? half_steps : 1);

    // 2. Cellular Sheaf-Hodge 1-Form Holonomy & SOC Thermostat Cascade over N Agents (capped stack 256)
    int na = (n_agents <= 256) ? n_agents : 256;
    float x[256];
    for (int i = 0; i < na; ++i) {
      x[i] = ((float)(lcg_step(rng) & 2047u) / 1023.5f) - 1.0f;
    }
    // Twisted sheaf connection on cycle edge (na-1, 0) proportional to alpha (holonomy obstruction)
    float twist = 1.0f - 2.0f * alpha;
    float step_eta = 0.18f;
    for (int s = 0; s < 32; ++s) {
      float x0_old = x[0];
      float x_prev = x[na - 1];
      for (int i = 0; i < na; ++i) {
        float left_pred = (i == 0) ? (twist * x_prev) : x_prev;
        float right_val = (i == na - 1) ? (twist * x0_old) : x[i + 1];
        x_prev = x[i];
        float lap = (x[i] - left_pred) + (x[i] - right_val);
        x[i] -= step_eta * lap;
      }
    }
    float e_hol = 0.0f;
    for (int i = 0; i < na; ++i) {
      int j = (i + 1) % na;
      float conn = (i == na - 1) ? twist : 1.0f;
      float diff = x[j] - conn * x[i];
      e_hol += diff * diff;
    }
    disagree_acc += e_hol / (float)na;

    // 3. SOC Homeostatic Thermostat pinning (T655) starting from gain_k
    float k_ctrl = gain_k;
    float target_lo = 0.333f * (float)na;
    float target_hi = 0.667f * (float)na;
    int last_av = 1;
    for (int ep = 0; ep < 18; ++ep) {
      int active_cnt = 1;
      float energy = k_ctrl;
      for (int v = 1; v < na; ++v) {
        float thresh = 10.0f + (float)(v % 5) + 0.06f * (float)v;
        if (energy >= thresh) {
          active_cnt++;
          energy = 0.52f * energy + 0.50f * k_ctrl;
        } else {
          break;
        }
      }
      last_av = active_cnt;
      if ((float)active_cnt < target_lo) {
        k_ctrl += 0.85f;
      } else if ((float)active_cnt > target_hi && k_ctrl > 1.0f) {
        k_ctrl -= 0.85f;
      }
    }
    soc_av_acc += (float)last_av / (float)na;
  }

  float inv_rep = 1.0f / (float)replicas;
  out[cell_idx].alpha = alpha;
  out[cell_idx].gain_k = gain_k;
  out[cell_idx].untaxed_osc = osc_untaxed_acc * inv_rep;
  out[cell_idx].curl_taxed_osc = osc_taxed_acc * inv_rep;
  out[cell_idx].sheaf_disagreement = disagree_acc * inv_rep;
  out[cell_idx].soc_pinned_avalanche = soc_av_acc * inv_rep;
}

#ifdef __CUDACC__
__global__ void k_sheaf_swarm(
    int total_cells,
    int grid_n,
    int replicas,
    int n_agents,
    int steps,
    SwarmCellResult *out) {
  int idx = blockIdx.x * blockDim.x + threadIdx.x;
  if (idx < total_cells) {
    simulate_single_cell(idx, grid_n, replicas, n_agents, steps, out);
  }
}
#endif

int main(int argc, char **argv) {
  int grid_n = 21;
  int replicas = 128;
  int n_agents = 64;
  int steps = 120;
  std::string out_path = "phase_diagram_telemetry.json";

  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--grid" && i + 1 < argc) grid_n = std::atoi(argv[++i]);
    else if (a == "--replicas" && i + 1 < argc) replicas = std::atoi(argv[++i]);
    else if (a == "--agents" && i + 1 < argc) n_agents = std::atoi(argv[++i]);
    else if (a == "--steps" && i + 1 < argc) steps = std::atoi(argv[++i]);
    else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
  }

  int total_cells = grid_n * grid_n;
  std::vector<SwarmCellResult> host_res(total_cells);

  std::string backend = "OpenMP_CPU";
  std::string device_name = "CPU_Fallback";
  int cc_major = 0, cc_minor = 0;
  double vram_gb = 0.0;

  auto t0 = std::chrono::high_resolution_clock::now();

#ifdef __CUDACC__
  int dev_count = 0;
  cudaError_t err = cudaGetDeviceCount(&dev_count);
  if (err == cudaSuccess && dev_count > 0) {
    cudaDeviceProp prop;
    cudaGetDeviceProperties(&prop, 0);
    backend = "CUDA_GPU";
    device_name = prop.name;
    cc_major = prop.major;
    cc_minor = prop.minor;
    vram_gb = (double)prop.totalGlobalMem / (1024.0 * 1024.0 * 1024.0);

    SwarmCellResult *d_out = nullptr;
    cudaMalloc(&d_out, sizeof(SwarmCellResult) * total_cells);
    int threads = 128;
    int blocks = (total_cells + threads - 1) / threads;
    k_sheaf_swarm<<<blocks, threads>>>(total_cells, grid_n, replicas, n_agents, steps, d_out);
    cudaError_t kerr = cudaDeviceSynchronize();
    if (kerr != cudaSuccess) {
      std::cerr << "[WARN] CUDA kernel launch error: " << cudaGetErrorString(kerr)
                << " -> falling back to CPU execution\n";
      backend = "CUDA_Host_Fallback";
      for (int idx = 0; idx < total_cells; ++idx) {
        simulate_single_cell(idx, grid_n, replicas, n_agents, steps, host_res.data());
      }
    } else {
      cudaMemcpy(host_res.data(), d_out, sizeof(SwarmCellResult) * total_cells, cudaMemcpyDeviceToHost);
    }
    cudaFree(d_out);
  } else {
    for (int idx = 0; idx < total_cells; ++idx) {
      simulate_single_cell(idx, grid_n, replicas, n_agents, steps, host_res.data());
    }
  }
#else
#pragma omp parallel for schedule(dynamic)
  for (int idx = 0; idx < total_cells; ++idx) {
    simulate_single_cell(idx, grid_n, replicas, n_agents, steps, host_res.data());
  }
#endif

  auto t1 = std::chrono::high_resolution_clock::now();
  double elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

  // Extract 1D slice along alpha in [0, 1] (averaging over gain_k) to pinpoint alpha_c = 1/3
  std::vector<float> slice_alpha(grid_n, 0.0f);
  std::vector<float> slice_untaxed(grid_n, 0.0f);
  std::vector<float> slice_taxed(grid_n, 0.0f);
  std::vector<float> slice_sheaf(grid_n, 0.0f);
  std::vector<float> slice_soc(grid_n, 0.0f);

  for (int gx = 0; gx < grid_n; ++gx) {
    slice_alpha[gx] = host_res[gx * grid_n].alpha;
    for (int gy = 0; gy < grid_n; ++gy) {
      const auto &c = host_res[gx * grid_n + gy];
      slice_untaxed[gx] += c.untaxed_osc / (float)grid_n;
      slice_taxed[gx] += c.curl_taxed_osc / (float)grid_n;
      slice_sheaf[gx] += c.sheaf_disagreement / (float)grid_n;
      slice_soc[gx] += c.soc_pinned_avalanche / (float)grid_n;
    }
  }

  int idx_sub = (int)(0.20f * (grid_n - 1));
  int idx_sup = (int)(0.60f * (grid_n - 1));
  float sub_osc = slice_untaxed[idx_sub];
  float sup_osc = slice_untaxed[idx_sup];
  float tax_osc = slice_taxed[idx_sup];

  double total_agent_steps =
      (double)total_cells * (double)replicas * (double)(steps + 32 * n_agents + 18 * n_agents);
  double throughput_mops = (total_agent_steps / 1e6) / (elapsed_ms / 1000.0 + 1e-9);

  std::ofstream ofs(out_path);
  ofs << "{\n";
  ofs << "  \"backend\": \"" << backend << "\",\n";
  ofs << "  \"device_name\": \"" << device_name << "\",\n";
  ofs << "  \"compute_capability\": \"" << cc_major << "." << cc_minor << "\",\n";
  ofs << "  \"vram_gb\": " << vram_gb << ",\n";
  ofs << "  \"grid_n\": " << grid_n << ",\n";
  ofs << "  \"total_cells\": " << total_cells << ",\n";
  ofs << "  \"replicas\": " << replicas << ",\n";
  ofs << "  \"n_agents\": " << n_agents << ",\n";
  ofs << "  \"steps\": " << steps << ",\n";
  ofs << "  \"elapsed_ms\": " << elapsed_ms << ",\n";
  ofs << "  \"throughput_million_ops_per_sec\": " << throughput_mops << ",\n";
  ofs << "  \"theoretical_alpha_c\": 0.3333333,\n";
  ofs << "  \"summary\": {\n";
  ofs << "    \"subcritical_alpha_0_20_osc\": " << sub_osc << ",\n";
  ofs << "    \"supercritical_alpha_0_60_untaxed_osc\": " << sup_osc << ",\n";
  ofs << "    \"supercritical_alpha_0_60_curl_taxed_osc\": " << tax_osc << ",\n";
  ofs << "    \"phase_transition_verified\": "
      << ((sub_osc < 0.08f && sup_osc > 0.85f && tax_osc < 0.08f) ? "true" : "false") << "\n";
  ofs << "  },\n";
  ofs << "  \"alpha_slice\": [\n";
  for (int gx = 0; gx < grid_n; ++gx) {
    ofs << "    {\"alpha\": " << slice_alpha[gx]
        << ", \"untaxed_osc\": " << slice_untaxed[gx]
        << ", \"curl_taxed_osc\": " << slice_taxed[gx]
        << ", \"sheaf_holonomy_energy\": " << slice_sheaf[gx]
        << ", \"soc_avalanche_frac\": " << slice_soc[gx] << "}"
        << (gx + 1 < grid_n ? "," : "") << "\n";
  }
  ofs << "  ],\n";
  ofs << "  \"grid_untaxed_matrix\": [\n";
  for (int gx = 0; gx < grid_n; ++gx) {
    ofs << "    [";
    for (int gy = 0; gy < grid_n; ++gy) {
      ofs << host_res[gx * grid_n + gy].untaxed_osc << (gy + 1 < grid_n ? ", " : "");
    }
    ofs << "]" << (gx + 1 < grid_n ? "," : "") << "\n";
  }
  ofs << "  ],\n";
  ofs << "  \"grid_taxed_matrix\": [\n";
  for (int gx = 0; gx < grid_n; ++gx) {
    ofs << "    [";
    for (int gy = 0; gy < grid_n; ++gy) {
      ofs << host_res[gx * grid_n + gy].curl_taxed_osc << (gy + 1 < grid_n ? ", " : "");
    }
    ofs << "]" << (gx + 1 < grid_n ? "," : "") << "\n";
  }
  ofs << "  ]\n";
  ofs << "}\n";
  ofs.close();

  std::cout << "[cuda_sheaf_swarm] backend=" << backend << " (" << device_name << ")"
            << " grid=" << grid_n << "x" << grid_n << " elapsed=" << elapsed_ms << "ms"
            << " | sub(0.2)=" << sub_osc << " -> sup(0.6)=" << sup_osc
            << " -> taxed(0.6)=" << tax_osc << "\n";
  return 0;
}
