FROM nvidia/cuda:12.8.1-devel-ubuntu24.04

ENV DEBIAN_FRONTEND=noninteractive \
    PYTHONUNBUFFERED=1 \
    PIP_NO_CACHE_DIR=1 \
    HF_HUB_ENABLE_HF_TRANSFER=1

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    git \
    build-essential \
    g++ \
    libgomp1 \
    python3 \
    python3-dev \
    python3-pip \
    python3-venv \
    && rm -rf /var/lib/apt/lists/*

COPY --from=ghcr.io/astral-sh/uv:latest /uv /usr/local/bin/uv

# Install PyTorch 2.11.0+cu128 (native Blackwell sm_120 + Hopper/Ada/Ampere support) & stack
RUN uv pip install --system --break-system-packages \
    --index-url https://download.pytorch.org/whl/cu128 \
    torch==2.11.0+cu128 && \
    uv pip install --system --break-system-packages \
    transformers \
    accelerate \
    safetensors \
    scipy \
    numpy \
    matplotlib \
    pillow \
    fastapi \
    "uvicorn[standard]" \
    gradio \
    "huggingface_hub[hf_transfer]"

# Ubuntu 24.04 ships with `ubuntu` at uid=1000; replace cleanly with HF Spaces `user` (uid=1000)
RUN (userdel -r ubuntu 2>/dev/null || true) && \
    useradd -m -u 1000 -s /bin/bash user && \
    mkdir -p /data /home/user/app/bin /tmp/hf_cache && \
    chown -R user:user /data /home/user /tmp/hf_cache

USER user
WORKDIR /home/user/app

ENV HOME=/home/user \
    PATH="/home/user/.moon/bin:/usr/local/cuda/bin:/usr/local/bin:/usr/bin:/bin" \
    HF_HOME=/tmp/hf_cache \
    MPLCONFIGDIR=/tmp/mpl_cache \
    PORT=7860

# Install MoonBit toolchain & clone vv0101v01/b1
RUN curl -fsSL https://cli.moonbitlang.com/install/unix.sh | bash && \
    git clone --depth 1 https://github.com/vv0101v01/b1.git /home/user/app/b1

# Overlay Batch 23 (foundation/b23, T665–T679, A211–A218, 902 PASS) & pre-compile all native verifiers
COPY --chown=user:user b1_overlay/ /home/user/app/b1/
COPY --chown=user:user b1_batch23.patch /home/user/app/b1_batch23.patch

RUN cd /home/user/app/b1 && \
    moon update && \
    moon run cmd/tools --target native -- stats && \
    moon run cmd/tools --target native -- audit && \
    moon run cmd/tools --target native -- dups --short && \
    moon run cmd/tools --target native -- synthesize --check && \
    moon run cmd/synth --target native -- --specs && \
    moon run cmd/emerg --target native -- --check && \
    moon run cmd/main --target native > /tmp/b1_smoke.txt && \
    rm -f /tmp/b1_smoke.txt

COPY --chown=user:user cuda_sheaf_swarm.cu /home/user/app/cuda_sheaf_swarm.cu

# Compile both CUDA multi-arch (incl. Blackwell sm_120 + PTX) and OpenMP CPU binaries
RUN (nvcc -O3 --use_fast_math \
      -gencode arch=compute_80,code=sm_80 \
      -gencode arch=compute_86,code=sm_86 \
      -gencode arch=compute_89,code=sm_89 \
      -gencode arch=compute_90,code=sm_90 \
      -gencode arch=compute_120,code=sm_120 \
      -gencode arch=compute_120,code=compute_120 \
      /home/user/app/cuda_sheaf_swarm.cu -o /home/user/app/bin/sheaf_swarm_cuda \
    || nvcc -O3 --use_fast_math \
      -gencode arch=compute_80,code=sm_80 \
      -gencode arch=compute_89,code=sm_89 \
      -gencode arch=compute_90,code=compute_90 \
      /home/user/app/cuda_sheaf_swarm.cu -o /home/user/app/bin/sheaf_swarm_cuda) && \
    g++ -O3 -std=c++17 -fopenmp -x c++ \
      /home/user/app/cuda_sheaf_swarm.cu -o /home/user/app/bin/sheaf_swarm_cpu

USER root
RUN uv pip install --system --break-system-packages pyarrow
USER user

COPY --chown=user:user campaign_engine.py cse_tensor_ast.py cse_capability_bench.py cse_rope_fusion_bench.py cse_phase5_distill_bench.py server.py /home/user/app/

EXPOSE 7860

CMD ["python3", "-u", "/home/user/app/server.py"]
