///|
/// foundation/b23/exact_tir_bridge.mbt — 零浮點神經符號工具調用精確算式核驗橋（Exact TIR Kernel Bridge）
///
/// 支援 `<2B` 模型將自然語言數學題（GSM8K / MATH-500 / AIME）轉譯為符號表達式並交由
/// `@core.Rat` 有理數與精確組合／數論算子零浮點求值：
///   - 四則與負號：`+`, `-`, `*`, `/`, 一元 `+/-`, 括號 `(...)`
///   - 精確整數次方：`r ^ k`（含負整數次方 `(p/q)^(-k) = (q/p)^k`）
///   - 組合與數論內建函式：
///       `comb(n, k)` / `C(n, k)`、`perm(n, k)` / `P(n, k)`、`fact(n)`、
///       `gcd(a, b)`、`lcm(a, b)`、`mod(a, m)`、`powmod(a, e, m)`、
///       `invmod(a, m)`、`isqrt(n)`、`abs(x)`、`floor(x)`、`ceil(x)`

///|
priv enum TirTok {
  TNum(Int64)
  TIdent(String)
  TPlus
  TMinus
  TMul
  TDiv
  TPow
  TLParen
  TRParen
  TComma
}

///|
fn tir_is_alpha(c : Char) -> Bool {
  let code = c.to_int()
  (code >= 65 && code <= 90) || (code >= 97 && code <= 122) || c == '_'
}

///|
fn tir_is_digit(c : Char) -> Bool {
  let code = c.to_int()
  code >= 48 && code <= 57
}

///|
fn tir_lex(raw : String) -> Array[TirTok] {
  let cs = raw.to_array()
  let n = cs.length()
  let raw_toks : Array[TirTok] = []
  let mut i = 0
  let mut depth = 0
  while i < n {
    let c = cs[i]
    if c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '`' || c == '$' {
      i = i + 1
    } else if tir_is_digit(c) {
      let mut v = 0L
      let mut digits = 0
      while i < n && (tir_is_digit(cs[i]) || cs[i] == ',') {
        if cs[i] == ',' {
          // 僅當逗號後緊跟恰好三位數字（如 `1,000`）且不在函式括號參數中時視為千分位；
          // 為避免與 `comb(10,3)` 衝突，詞法層一律保留 `,` 為 `TComma`，千分位由上層預清洗處理！
          break
        }
        if digits < 18 {
          v = v * 10L + (cs[i].to_int() - 48).to_int64()
        }
        digits = digits + 1
        i = i + 1
      }
      // 支援有限小數如 `0.25` -> `(25 / 100)` 精確轉化為有理數，絕不使用浮點！
      if i + 1 < n && cs[i] == '.' && tir_is_digit(cs[i + 1]) {
        i = i + 1
        let mut frac_num = v
        let mut frac_den = 1L
        let mut fdigits = 0
        while i < n && tir_is_digit(cs[i]) {
          if fdigits < 9 {
            frac_num = frac_num * 10L + (cs[i].to_int() - 48).to_int64()
            frac_den = frac_den * 10L
          }
          fdigits = fdigits + 1
          i = i + 1
        }
        raw_toks.push(TLParen)
        raw_toks.push(TNum(frac_num))
        raw_toks.push(TDiv)
        raw_toks.push(TNum(frac_den))
        raw_toks.push(TRParen)
      } else {
        raw_toks.push(TNum(v))
      }
    } else if tir_is_alpha(c) {
      let sb = StringBuilder()
      while i < n && (tir_is_alpha(cs[i]) || tir_is_digit(cs[i])) {
        sb.write_char(cs[i])
        i = i + 1
      }
      raw_toks.push(TIdent(sb.to_string()))
    } else if c == '+' {
      raw_toks.push(TPlus)
      i = i + 1
    } else if c == '-' {
      raw_toks.push(TMinus)
      i = i + 1
    } else if c == '*' {
      if i + 1 < n && cs[i + 1] == '*' {
        raw_toks.push(TPow)
        i = i + 2
      } else {
        raw_toks.push(TMul)
        i = i + 1
      }
    } else if c == '/' {
      raw_toks.push(TDiv)
      i = i + 1
    } else if c == '%' {
      raw_toks.push(TIdent("modop"))
      i = i + 1
    } else if c == '^' {
      raw_toks.push(TPow)
      i = i + 1
    } else if c == '(' || c == '[' || c == '{' {
      raw_toks.push(TLParen)
      depth = depth + 1
      i = i + 1
    } else if c == ')' || c == ']' || c == '}' {
      if depth > 0 {
        raw_toks.push(TRParen)
        depth = depth - 1
      }
      i = i + 1
    } else if c == ',' {
      raw_toks.push(TComma)
      i = i + 1
    } else {
      i = i + 1
    }
  }
  while depth > 0 {
    raw_toks.push(TRParen)
    depth = depth - 1
  }
  // 補齊隱式乘法：`2(3+4)` 或 `(2+3)(4+5)`（注意 `ident(` 為函式呼叫不可加乘號！）
  let out : Array[TirTok] = []
  for idx in 0..<raw_toks.length() {
    let cur = raw_toks[idx]
    if idx > 0 {
      let prev = raw_toks[idx - 1]
      let prev_val = match prev {
        TNum(_) | TRParen => true
        _ => false
      }
      let cur_starts = match cur {
        TLParen | TIdent(_) | TNum(_) => true
        _ => false
      }
      let is_mod_infix = match cur {
        TIdent(name) => name == "modop"
        _ => false
      }
      if prev_val && cur_starts && !is_mod_infix {
        out.push(TMul)
      }
    }
    out.push(cur)
  }
  out
}

///|
fn tir_rat_int(r : @core.Rat) -> Int64? {
  let Rat(num, den) = r
  if den == 1L {
    Some(num)
  } else {
    None
  }
}

///|
fn tir_exact_comb(n : Int64, k : Int64) -> Int64? {
  if n < 0L || k < 0L || k > n || n > 62L {
    return if k > n && n >= 0L && k >= 0L { Some(0L) } else { None }
  }
  let kk = if k > n - k { n - k } else { k }
  let mut res = 1L
  let mut step = 1L
  while step <= kk {
    let num_factor = n - kk + step
    let g = @core.gcd64(res, step)
    let r_div = res / g
    let s_div = step / g
    res = r_div * (num_factor / s_div)
    step = step + 1L
  }
  Some(res)
}

///|
fn tir_exact_perm(n : Int64, k : Int64) -> Int64? {
  if n < 0L || k < 0L || k > n || k > 20L {
    return if k > n && n >= 0L && k >= 0L { Some(0L) } else { None }
  }
  let mut res = 1L
  let mut i = 0L
  while i < k {
    res = res * (n - i)
    i = i + 1L
  }
  Some(res)
}

///|
fn tir_exact_powmod(base : Int64, exp : Int64, m : Int64) -> Int64? {
  if m <= 0L || exp < 0L {
    return None
  }
  if m == 1L {
    return Some(0L)
  }
  let mut b = base % m
  if b < 0L {
    b = b + m
  }
  let mut e = exp
  let mut acc = 1L % m
  while e > 0L {
    if e % 2L == 1L {
      acc = @core.mul_mod64(acc, b, m)
    }
    b = @core.mul_mod64(b, b, m)
    e = e / 2L
  }
  Some(acc)
}

///|
fn tir_rat_pow(base : @core.Rat, exp : Int64) -> @core.Rat? {
  if exp == 0L {
    return Some(@core.Rat::one())
  }
  let abs_e = if exp < 0L { -exp } else { exp }
  if abs_e > 50L {
    return None
  }
  let Rat(num, den) = base
  if exp < 0L && num == 0L {
    return None
  }
  let mut cur = if exp < 0L { @core.Rat::make(den, num) } else { base }
  let mut res = @core.Rat::one()
  let mut e = abs_e
  while e > 0L {
    if e % 2L == 1L {
      res = res.mul(cur)
    }
    cur = cur.mul(cur)
    e = e / 2L
  }
  Some(res)
}

///|
fn tir_eval_func(name : String, args : Array[@core.Rat]) -> @core.Rat? {
  let low = name.to_lower()
  if (low == "comb" || low == "c" || low == "binom" || low == "choose") &&
    args.length() == 2 {
    match (tir_rat_int(args[0]), tir_rat_int(args[1])) {
      (Some(n), Some(k)) =>
        match tir_exact_comb(n, k) {
          Some(v) => Some(@core.Rat::make(v, 1L))
          None => None
        }
      _ => None
    }
  } else if (low == "perm" || low == "p") && args.length() == 2 {
    match (tir_rat_int(args[0]), tir_rat_int(args[1])) {
      (Some(n), Some(k)) =>
        match tir_exact_perm(n, k) {
          Some(v) => Some(@core.Rat::make(v, 1L))
          None => None
        }
      _ => None
    }
  } else if (low == "fact" || low == "factorial") && args.length() == 1 {
    match tir_rat_int(args[0]) {
      Some(n) =>
        match tir_exact_perm(n, n) {
          Some(v) => Some(@core.Rat::make(v, 1L))
          None => None
        }
      None => None
    }
  } else if low == "gcd" && args.length() == 2 {
    match (tir_rat_int(args[0]), tir_rat_int(args[1])) {
      (Some(a), Some(b)) => Some(@core.Rat::make(@core.gcd64(a, b), 1L))
      _ => None
    }
  } else if low == "lcm" && args.length() == 2 {
    match (tir_rat_int(args[0]), tir_rat_int(args[1])) {
      (Some(a), Some(b)) => {
        if a == 0L || b == 0L {
          return Some(@core.Rat::zero())
        }
        let g = @core.gcd64(a, b)
        let v = (if a < 0L { -a } else { a }) / g * (if b < 0L { -b } else { b })
        Some(@core.Rat::make(v, 1L))
      }
      _ => None
    }
  } else if low == "mod" && args.length() == 2 {
    match (tir_rat_int(args[0]), tir_rat_int(args[1])) {
      (Some(a), Some(m)) =>
        if m <= 0L {
          None
        } else {
          let r = a % m
          Some(@core.Rat::make(if r < 0L { r + m } else { r }, 1L))
        }
      _ => None
    }
  } else if low == "powmod" && args.length() == 3 {
    match (tir_rat_int(args[0]), tir_rat_int(args[1]), tir_rat_int(args[2])) {
      (Some(a), Some(e), Some(m)) =>
        match tir_exact_powmod(a, e, m) {
          Some(v) => Some(@core.Rat::make(v, 1L))
          None => None
        }
      _ => None
    }
  } else if low == "invmod" && args.length() == 2 {
    match (tir_rat_int(args[0]), tir_rat_int(args[1])) {
      (Some(a), Some(m)) =>
        if m <= 1L || @core.gcd64(a, m) != 1L {
          None
        } else {
          Some(@core.Rat::make(@core.mod_inverse(a, m), 1L))
        }
      _ => None
    }
  } else if (low == "isqrt" || low == "sqrt") && args.length() == 1 {
    let Rat(num, den) = args[0]
    if num < 0L || den <= 0L {
      None
    } else {
      let sn = @core.isqrt64(num)
      let sd = @core.isqrt64(den)
      if sn * sn == num && sd * sd == den {
        Some(@core.Rat::make(sn, sd))
      } else {
        None
      }
    }
  } else if low == "abs" && args.length() == 1 {
    Some(args[0].abs())
  } else if low == "floor" && args.length() == 1 {
    let Rat(num, den) = args[0]
    let q = if num >= 0L || num % den == 0L {
      num / den
    } else {
      num / den - 1L
    }
    Some(@core.Rat::make(q, 1L))
  } else if low == "ceil" && args.length() == 1 {
    let Rat(num, den) = args[0]
    let q = if num <= 0L || num % den == 0L {
      num / den
    } else {
      num / den + 1L
    }
    Some(@core.Rat::make(q, 1L))
  } else {
    None
  }
}

///|
fn tir_parse_expr(toks : Array[TirTok], pos : Array[Int]) -> @core.Rat? {
  let mut lhs = match tir_parse_term(toks, pos) {
    Some(v) => v
    None => return None
  }
  while pos[0] < toks.length() {
    match toks[pos[0]] {
      TPlus => {
        pos[0] = pos[0] + 1
        match tir_parse_term(toks, pos) {
          Some(rhs) => lhs = lhs.add(rhs)
          None => return None
        }
      }
      TMinus => {
        pos[0] = pos[0] + 1
        match tir_parse_term(toks, pos) {
          Some(rhs) => lhs = lhs.sub(rhs)
          None => return None
        }
      }
      _ => break
    }
  }
  Some(lhs)
}

///|
fn tir_parse_term(toks : Array[TirTok], pos : Array[Int]) -> @core.Rat? {
  let mut lhs = match tir_parse_unary(toks, pos) {
    Some(v) => v
    None => return None
  }
  while pos[0] < toks.length() {
    match toks[pos[0]] {
      TMul => {
        pos[0] = pos[0] + 1
        match tir_parse_unary(toks, pos) {
          Some(rhs) => lhs = lhs.mul(rhs)
          None => return None
        }
      }
      TDiv => {
        pos[0] = pos[0] + 1
        match tir_parse_unary(toks, pos) {
          Some(rhs) =>
            if rhs.is_zero() {
              return None
            } else {
              lhs = lhs.div(rhs)
            }
          None => return None
        }
      }
      TIdent(opname) =>
        if opname == "modop" {
          pos[0] = pos[0] + 1
          match tir_parse_unary(toks, pos) {
            Some(rhs) =>
              match tir_eval_func("mod", [lhs, rhs]) {
                Some(mv) => lhs = mv
                None => return None
              }
            None => return None
          }
        } else {
          break
        }
      _ => break
    }
  }
  Some(lhs)
}

///|
fn tir_parse_unary(toks : Array[TirTok], pos : Array[Int]) -> @core.Rat? {
  if pos[0] >= toks.length() {
    return None
  }
  match toks[pos[0]] {
    TPlus => {
      pos[0] = pos[0] + 1
      tir_parse_unary(toks, pos)
    }
    TMinus => {
      pos[0] = pos[0] + 1
      match tir_parse_unary(toks, pos) {
        Some(v) => Some(v.neg())
        None => None
      }
    }
    _ => tir_parse_pow(toks, pos)
  }
}

///|
fn tir_parse_pow(toks : Array[TirTok], pos : Array[Int]) -> @core.Rat? {
  let base = match tir_parse_atom(toks, pos) {
    Some(v) => v
    None => return None
  }
  if pos[0] < toks.length() {
    match toks[pos[0]] {
      TPow => {
        pos[0] = pos[0] + 1
        match tir_parse_unary(toks, pos) {
          Some(exp_r) =>
            match tir_rat_int(exp_r) {
              Some(ek) => tir_rat_pow(base, ek)
              None => None
            }
          None => None
        }
      }
      _ => Some(base)
    }
  } else {
    Some(base)
  }
}

///|
fn tir_parse_atom(toks : Array[TirTok], pos : Array[Int]) -> @core.Rat? {
  if pos[0] >= toks.length() {
    return None
  }
  match toks[pos[0]] {
    TNum(v) => {
      pos[0] = pos[0] + 1
      Some(@core.Rat::make(v, 1L))
    }
    TLParen => {
      pos[0] = pos[0] + 1
      let v = match tir_parse_expr(toks, pos) {
        Some(x) => x
        None => return None
      }
      if pos[0] < toks.length() {
        match toks[pos[0]] {
          TRParen => pos[0] = pos[0] + 1
          _ => return None
        }
      }
      Some(v)
    }
    TIdent(fname) => {
      pos[0] = pos[0] + 1
      if pos[0] >= toks.length() {
        return None
      }
      match toks[pos[0]] {
        TLParen => {
          pos[0] = pos[0] + 1
          let args : Array[@core.Rat] = []
          if pos[0] < toks.length() {
            match toks[pos[0]] {
              TRParen => pos[0] = pos[0] + 1
              _ => {
                while true {
                  match tir_parse_expr(toks, pos) {
                    Some(av) => args.push(av)
                    None => return None
                  }
                  if pos[0] < toks.length() {
                    match toks[pos[0]] {
                      TComma => pos[0] = pos[0] + 1
                      TRParen => {
                        pos[0] = pos[0] + 1
                        break
                      }
                      _ => return None
                    }
                  } else {
                    break
                  }
                }
              }
            }
          }
          tir_eval_func(fname, args)
        }
        _ => None
      }
    }
    _ => None
  }
}

///|
/// 單筆零浮點有理／組合／數論表達式精確求值（失敗回傳 `None`）。
pub fn b23_eval_exact_rat_expr(raw : String) -> @core.Rat? {
  let toks = tir_lex(raw)
  if toks.length() == 0 {
    return None
  }
  let pos : Array[Int] = [0]
  match tir_parse_expr(toks, pos) {
    Some(r) => if pos[0] == toks.length() { Some(r) } else { None }
    None => None
  }
}

///|
/// 批次 TSV 精確求值橋：
///   每行輸入：`id \t expr1 | expr2 | ...`
///   輸出 JSON：逐題回傳第一個成功精確求值之 `@core.Rat`（最簡整數 `"42"` 或最簡分數 `"17/24"`）。
pub fn b23_run_tsv_exact_eval(tsv_input : String) -> String {
  let lines = b23_split_char(tsv_input, '\n')
  let sb = StringBuilder()
  sb.write_string(
    "{\n  \"kernel\": \"moonbit-b23-exact-rat-tir\",\n  \"items\": [\n",
  )
  let mut total = 0
  let mut ok_cnt = 0
  let mut first_row = true
  for line in lines {
    if line.length() < 2 {
      continue
    }
    let cols = b23_split_char(line, '\t')
    if cols.length() < 2 {
      continue
    }
    let id_str = cols[0]
    let cands = b23_split_char(cols[1], '|')
    total = total + 1
    if !first_row {
      sb.write_string(",\n")
    }
    first_row = false
    let mut solved_str = ""
    let mut used_expr = ""
    for cand in cands {
      if solved_str == "" {
        match b23_eval_exact_rat_expr(cand) {
          Some(r) => {
            solved_str = r.to_string()
            used_expr = cand
          }
          None => ()
        }
      }
    }
    if solved_str != "" {
      ok_cnt = ok_cnt + 1
      sb.write_string(
        "    {\"id\": \"" +
        b23_json_escape(id_str) +
        "\", \"ok\": true, \"exact\": \"" +
        b23_json_escape(solved_str) +
        "\", \"expr\": \"" +
        b23_json_escape(used_expr) +
        "\"}",
      )
    } else {
      sb.write_string(
        "    {\"id\": \"" +
        b23_json_escape(id_str) +
        "\", \"ok\": false, \"exact\": \"\", \"expr\": \"\"}",
      )
    }
  }
  sb.write_string("\n  ],\n  \"total\": " + total.to_string())
  sb.write_string(",\n  \"evaluated\": " + ok_cnt.to_string() + "\n}\n")
  sb.to_string()
}
