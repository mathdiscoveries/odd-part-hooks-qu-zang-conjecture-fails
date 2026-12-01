# Blind First Reading: `OddPartHooksQuZangConjectureFails` (Draft 2)

- **Auditor:** `gemini-4-neon-xhigh` (`google` family, strictly disjoint from Spec/proof author `claude-opus-5-5` / `anthropic`)
- **Packet SHA-256:** `645122ea17d77d8a57654b19dde018795096bd12536b4f0b413acea7109ec4e3`
- **Primary files read before any prior audit or fidelity notes:**
  - `Challenge.lean`
  - `OddPartHooksQuZangConjectureFails/SpecDefs.lean`
  - `OddPartHooksQuZangConjectureFails/SpecExport.lean`
  - `OddPartHooksQuZangConjectureFails/Sanity.lean`
  - `OddPartHooksQuZangConjectureFails/Verify.lean`
  - `OddPartHooksQuZangConjectureFails/axioms.out`
  - `OddPartHooksQuZangConjectureFails/fidelity-packet.json`
  - `OddPartHooksQuZangConjectureFails/backtranslation.json`
  - `../evidence/theoretician/note-d1-desk.md`
  - `papers/odd-part-hooks-qu-zang-conjecture-fails/draft2/hughes-odd-part-hooks-qu-zang-conjecture-fails-draft2.tex` + `numbers.gen.tex`

## 1. Independent Reading of the 27 Frozen Spec Definitions

1. `gen` / `oddParts`: Course-of-values recursion on fuel `f`, enumerating weakly decreasing lists of odd positive natural numbers `1 <= a <= min(n, m)` summing to `n`, each appearing once. At `oddParts n := gen n n n`, fuel `n` and max part `n` never exclude any odd-part partition of `n` since every part is `>= 1`; `oddParts 0 = [[]]`, matching `OddPart(0) = {∅}`.
2. `conj`: `(l.filter (fun a => decide (j <= a))).length`, computing `lambda'_j = #{i : lambda_i >= j}` for every `j >= 1`.
3. `hook`: `(l.getD (i - 1) 0 - j) + (conj l j - i) + 1` (1-indexed). On any valid cell `(i, j) ∈ cells l` of a weakly decreasing partition `l ∈ oddParts n`, `1 <= i <= l.length`, `1 <= j <= lambda_i`, and `conj l j >= i`, so none of the three `Nat` subtractions truncate and the formula equals `(lambda_i - j) + (lambda'_j - i) + 1 >= 1`.
4. `cells` / `hooks` / `b`: `cells l` emits `(i, j)` for `1 <= i <= l.length`, `1 <= j <= lambda_i` without duplicates (`i - 1` never truncates); `hooks l` maps `hook l` over `cells l`; `b k n` sums `(hooks l).count k` over `l ∈ oddParts n`. Boundary values `b k 0 = 0`, `b 0 n = 0`, and `b k n = 0` for `k > n` match Section 2 of the Draft 2 manuscript and Section 1 of `note-d1-desk.md`.
5. `Conjecture17`: `∀ k n : Nat, k % 2 = 0 → 8 ≤ k → n ≠ k + 1 → b (k + 1) n ≤ b k n`. Exact match to Qu–Zang Conjecture 1.7 ("For even `k >= 8`, `b_{2,k}(n) >= b_{2,k+1}(n)` for all `n >= 0` and `n != k + 1`").
6. `cmax`: Pattern-matching lookup table on even `8 <= k <= 60` (`8 -> 0, 10 -> 5, 12 -> 7, ..., 60 -> 129`, fallback `0`). Independently verified all 27 entries against both `note-d1-desk.md` and `numbers.gen.tex` (`cert_rows`): zero discrepancies.
7. `partsGen` / `allParts` / `pcount` / `Tcount` / `Fcount`: Unrestricted partition enumerator (`allParts 0 = [[]]`), partition function `p(s)` (`p(0) = 1`), total parts `T(s) = L(s) = sum_{nu |- s} ell(nu)` (`T(0) = 0`), and `F(s) = sum_{nu |- s} floor(ell(nu)/2)` (`Nat` division by 2 is exact floor division). Exact match to Theorem `thm:compB` and Lemma `lem:divisor`.
8. `Plin`: Maps each `nu ∈ allParts (c / 2)` to `((H : Int) + 1 - (nu.length : Int) - 2 * (nu.headD 0 : Int)) / 2` and sums in `Int`. Verified that Lean 4's `HDiv` on `Int` is `Int.ediv`, which for divisor `2` equals mathematical floor division `floor(./2)` even for negative numerators (checked by hand at `H = 7, c = 10`: `[5]` gives `(-3)/2 = -2`, `[3,1,1]` gives `(-1)/2 = -1`, total `-4`, matching `Sanity.Plin_pos`). Empty partition `nu = []` uses `headD 0 = 0`, matching `nu_1 = 0`.
9. `oneOddSize` / `Ccount`: Filters `nu` to odd entries; `false` if empty, `true` iff all odd entries are identical. `Ccount c` counts such partitions of `c` (`Ccount 0 = 0`, OEIS A090868 for `c >= 1`). Exact match.
10. `Ccol`: Sums over even `a` in `0..c-1` and `u` in `a+1..c` of `(# partitions of u into odd parts >= a+1) * (# partitions of c-u into even parts <= a)`. Since nonempty `U` with odd parts `> a` has `|U| >= a + 1`, `a < c` and `a + 1 <= u <= c` are exact with zero truncation; at `u = c`, `allParts 0 = [[]]` gives factor `1` for empty `V`. Exact match to `[x^c] sum_{a >= 0 even} (O_{>a}(x) - 1) E_{<=a}(x)`.
11. `Rrow`: Sums over `j ∈ [2, c+1]` (`List.range' 2 c`, empty at `c = 0`) and `m ∈ [0, c+1-j]` of `(# partitions w of m into odd parts < j) * (# partitions e of c+1-j-m into even parts x with j <= x+1 and (e.length + eps + j) % 2 == 0)`. Since `x` is even, `x + 1` is odd, so `x + 1 >= j` iff `x + 1 >= w_j` (least odd `>= j`) iff `x >= w_j - 1 >= 2`; thus `e` is a partition into `h = e.length` positive even parts `>= w_j - 1` with `h ≡ j - eps (mod 2)` and `(j-1) + |w| + |e| = c`. Independently cross-checked against direct power-series expansion of the paper's `R_eps(x)` through `c = 10` for `eps ∈ {0, 1}`: exact match.
12. `tauL` / `sigmaL` / `tauSigmaExcess` / `tauConv` / `sigmaConv`: `tau(j)`, `sigma(j)` (with `d ∈ [1, j]`, never dividing by 0), `sum_{j=1}^J max(8*tau(j) - sigma(j), 0)` (intentional `Nat` truncating subtraction implementing `max(., 0)`), and the convolutions `sum_{j=1}^s tau(j) p(s-j)` and `sum_{j=1}^s sigma(j) p(s-j)` (`s - j` never truncates for `1 <= j <= s`). Exact match.
13. `cornerRest` / `rowRest` / `colRest`: Exact encodings of `sum_{r>=2} (lambda_r - 1)`, `(j - 1) + sum_{r>=2} (lambda_r - [lambda_r >= j])`, and `sum_{r<i} lambda_r + sum_{r>i} (lambda_r - 1)` (0-indexed `take (i-1)` is 1-indexed rows `1..i-1`; `drop i` is 1-indexed rows `i+1..ell`). Under `l ∈ oddParts n` and cell membership, all parts are odd `>= 1`, so no subtraction truncates.

## 2. Independent Reading of All 28 Compared Theorems

| # | Lean Theorem (`Spec.*`) | Blind Reading of Kernel Statement | Source Statement (`draft2.tex` / `note-d1-desk.md`) | Assessment |
|---:|---|---|---|---|
| 1 | `witness` | `b 10 13 = 5 ∧ b 11 13 = 6` | Prop `prop:witness` / Thm A(i): `b(10,13) = 5` and `b(11,13) = 6` | EXACT |
| 2 | `line` | `∀ k >= 3, b k (k+3) = 5 ∧ b (k+1) (k+3) = floor((k+3)/2)` (all parities) | Thm `thm:line` / Thm A(ii): same | EXACT |
| 3 | `fails_at_line` | `∀ even k >= 10, b k (k+3) < b (k+1) (k+3)` | Cor `cor:fails-line` / Thm A(ii): same (`k+3 != k+1` automatic) | EXACT |
| 4 | `fails_at_line_iff` | `∀ k >= 3, (b k (k+3) < b (k+1) (k+3) ↔ 9 <= k)` (all parities) | Cor `cor:fails-line-exact` / Thm A(ii): same | EXACT |
| 5 | `conjecture17_false` | `¬ Conjecture17` | Cor `cor:refutation` / Cor A: Qu–Zang Conjecture 1.7 is false | EXACT |
| 6 | `least_failure` | `∀ even k >= 8, ∀ n != k+1, b k n < b (k+1) n → 13 <= n` | Thm `thm:least` / Thm A(iii): least failing `n` is `>= 13` (paired with `witness`) | EXACT |
| 7 | `least_failure_unique` | `∀ even k >= 8, 13 != k+1 → b k 13 < b (k+1) 13 → k = 10` | Cor `cor:least-unique` / Thm A(iii): `(10,13)` is the unique failure at `n = 13` | EXACT |
| 8 | `k_eight` | `∀ n != 9, b 9 n <= b 8 n` | Prop `prop:k8` / Thm A(iv): conjecture holds at `k = 8` for all `n != 9` | EXACT |
| 9 | `bands` | `∀ even 8 <= k <= 60, ∀ n != k+1, b k n < b (k+1) n ↔ k+3 <= n ∧ (n-k) % 2 = 1 ∧ n - k <= cmax k` | Thm `thm:bands` / Thm A(iv): failures are `n = k+c`, `c` odd, `3 <= c <= c_max(k)` (`cmax 8 = 0` yields empty set; `k+3 <= n` prevents `n - k` truncation) | EXACT |
| 10 | `outside_corner` | `l ∈ oddParts n → (1,1) ∈ cells l → n - hook l 1 1 = cornerRest l ∧ (n - hook l 1 1) % 2 = 0` | Lemma `lem:outside`(a) / Lemma 1(a) (`hook l 1 1 <= n` automatic for `l ∈ oddParts n`) | EXACT |
| 11 | `outside_first_row` | `l ∈ oddParts n → (1,j) ∈ cells l → 2 <= j → n - hook l 1 j = rowRest l j ∧ ∀ a ∈ l.drop 1, 1 <= a - [j <= a]` | Lemma `lem:outside`(b) / Lemma 1(b) | EXACT |
| 12 | `outside_first_col` | `l ∈ oddParts n → (i,1) ∈ cells l → 2 <= i → n - hook l i 1 = colRest l i` | Lemma `lem:outside`(c) / Lemma 1(c) | EXACT |
| 13 | `outside_interior` | `l ∈ oddParts n → (i,j) ∈ cells l → 2 <= i → 2 <= j → l.getD (i-1) 0 + (conj l j - i + 1)*(j - 1) <= n - hook l i j ∧ hook l i j + 2 <= n - hook l i j ∧ 4 <= n - hook l i j` | Lemma `lem:outside`(d) / Lemma 1(d): `c >= (j+a)+(g+1)(j-1) >= H+2` and `c >= 4` | EXACT |
| 14 | `tau_sigma_tail` | `∀ j >= 64, 8 * tauL j <= sigmaL j` | Lemma `lem:divisor` / §8.2: `8 tau(j) <= sigma(j)` for `j >= 64` | EXACT |
| 15 | `tau_sigma_head` | `tauSigmaExcess 63 = 199` | Lemma `lem:divisor` / §8.2: sum of positive `8 tau(j) - sigma(j)` over `1 <= j <= 63` is `199` | EXACT |
| 16 | `pcount_mono` | `s <= t → pcount s <= pcount t` | Lemma `lem:divisor` proof & Thm `thm:compD` proof: `p` is nondecreasing | EXACT |
| 17 | `Tcount_eq_sum_tau` | `∀ s, Tcount s = tauConv s` | Lemma `lem:divisor` proof / §8.2: `L(s) = sum_{j=1}^s tau(j) p(s-j)` | EXACT |
| 18 | `mul_pcount_eq_sum_sigma` | `∀ s, s * pcount s = sigmaConv s` | Lemma `lem:divisor` proof / §8.2: `s p(s) = sum_{j=1}^s sigma(j) p(s-j)` | EXACT |
| 19 | `eight_T_le` | `∀ s, 8 * Tcount s <= (s + 199) * pcount s` | Lemma `lem:divisor` / §8.2: `8 L(s) <= (s + 199) p(s)` (`s >= 0`) | EXACT |
| 20 | `five_T_lt` | `∀ s >= 332, 5 * Tcount s < s * pcount s` | Lemma `lem:divisor` / §8.2: `5 L(s) < s p(s)` (`s >= 332`) | EXACT |
| 21 | `Ccount_odd_le` | `∀ s, Ccount (2*s + 1) <= pcount s + 2 * Tcount s` | Thm `thm:compD` proof / §8.2: `C(2s + 1) <= p(s) + 2 L(s)` | EXACT |
| 22 | `Plin_even` | `∀ H c, H % 2 = 0 → Plin H c = p(c/2)*(H/2) - T(c/2) - F(c/2)` (in `Int`) | Thm `thm:compB` / Companion B: closed form for even `H` (holds for all `c`, specializing to `c = 2s`) | EXACT |
| 23 | `Plin_odd` | `∀ H c, H % 2 = 1 → Plin H c = p(c/2)*((H+1)/2) - 2*T(c/2) + F(c/2)` (in `Int`) | Thm `thm:compB` / Companion B: closed form for odd `H` | EXACT |
| 24 | `Ccol_eq_Ccount` | `∀ c, Ccol c = Ccount c` | Thm `thm:compB` / Companion B: GF coefficient form of `C(c)` equals single-odd-size partition count (OEIS A090868, `C(0) = 0`) | EXACT |
| 25 | `compB` | `∀ c H, c <= H → 1 <= H → (b H (H+c) : Int) = (if c % 2 = 0 then Plin H c else 0) + Rrow (H % 2) c + Ccount c` | Thm `thm:compB` / Companion B: fixed-complement decomposition for `c >= 0, H >= max(c, 1)` | EXACT |
| 26 | `compB_sharp` | `∀ c >= 2, (b (c-1) (2*c-1) : Int) = (if c % 2 = 0 then Plin (c-1) c else 0) + Rrow ((c-1) % 2) c + Ccount c + (if c % 2 = 0 then 1 else -1)` | Thm `thm:compB` / Companion B: sharpness discrepancy `+1` (even `c`), `-1` (odd `c`) at `H = c - 1` (`c >= 2`) | EXACT |
| 27 | `compB_odd_parity` | `∀ c H, c % 2 = 1 → c <= H → b (H+2) (H+2+c) = b H (H+c)` | Thm `thm:compB` / Companion B: for odd `c`, `b(H, H+c)` depends on `H >= c` only through `H mod 2` (`1 <= H` implied by `c % 2 = 1 ∧ c <= H`) | EXACT |
| 28 | `compB_even_affine` | `∀ c H, c % 2 = 0 → c <= H → 1 <= H → (b (H+2) (H+2+c) : Int) = (b H (H+c) : Int) + (pcount (c/2) : Int)` | Thm `thm:compB` / Companion B: for even `c`, `b(H, H+c)` is affine in `H` within each parity class with slope `p(c/2)/2` (step `+2` adds `p(c/2)`) | EXACT |

## 3. Footgun, Sanity, Axiom, and Max-Lean Audit

- **Footguns (39 entries in `fidelity-packet.json`):** Every single `HMod.hMod at Nat` is modulo `2` (parity) or modulo `d ∈ [1, j]` (`d >= 1` in `tauL`/`sigmaL`). Every `HDiv.hDiv at Nat` is division by `2` (`floor(./2)`). The sole `HDiv.hDiv at Int` (`Plin`) is `Int.ediv` by `2`, which is exact floor division even for negative integers. Every `HSub.hSub at Nat` is guarded against underflow by range bounds (`cells`, `Ccol`, `Rrow`, `tauConv`, `sigmaConv`), hypothesis bounds (`bands` via `k + 3 <= n`, `compB_sharp` via `2 <= c`, `outside_*` via `l ∈ oddParts n` and cell membership), or is an intentional `max(., 0)` encoding (`tauSigmaExcess`). Zero accidental truncations or silent edge-case bugs found.
- **Sanity & non-vacuity (`Sanity.lean`):** All 27 custom Spec definitions have kernel-checked (`decide +kernel`) positive and negative tests, plus a planted mutant (`hookMutant`) explicitly rejected. All 25 theorems with hypotheses/binders have exact kernel-checked `∃ ..., True` non-vacuity witnesses, and the 3 closed statements have concrete checks.
- **Axioms (`axioms.out` / `Verify.lean`):** All 28 `Spec.*` theorems depend only on subsets of the standard three axioms `[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, zero custom axioms.
- **Max-Lean & Atomic-Hypothesis compliance:** Zero bundled `Hyp` structs appear anywhere in `Challenge.lean`. The 3 unformalized main results (`thm:compD`, `thm:compC-finite`, `thm:compC-asymp`) have concrete, non-trivial barriers:
  - `thm:compD`: its core building blocks (`thm:compB`, `lem:divisor`, `Ccount_odd_le`) ARE formalized in Lean 4; the full `1 <= c <= k` statement requires both the `U(q)` first-row difference bound (`c >= 664`) and a 663-case finite join (`1 <= c <= 663`) where enumerative `allParts 331` (`p(331) ~ 6.7e16`) is intractable without fast recurrence-proved evaluators plus big-integer kernel certificates (`kernel_compute_ceiling` for the finite join).
  - `thm:compC-finite`: depends on Dong–Ji (2024, Section 5) log-concavity of `q(s)` for `s >= 33` (`external_published_theorem` not in Mathlib) plus exact computation through `n = 30,000` (`q(30000)` ~ 220 digits; `kernel_compute_ceiling`).
  - `thm:compC-asymp`: depends on Dong–Ji (2024, Theorems 1.2–1.3) quantitative Bessel asymptotics and uniform circle-method saddle-point analysis (`external_published_theorem` / `unformalized_analytic_infrastructure`).

## 4. Blind Verdict

**Preliminary blind verdict: PASS (0 blocking REDs).** All 28 compared theorems in `Challenge.lean` faithfully match their prose counterparts in `draft2.tex` and `note-d1-desk.md`. Ready to verify against `ourotrix check-lean`, `trust-boundary.json`, and `fidelity-audit.json`.

---

## 5. Round 2 Independent Blind Reading: 6 Added Definitions and 14 Added Theorems

- **Round 2 Auditor:** `gemini-4-neon-xhigh` (`google` family, strictly disjoint from author `claude-opus-5-5` / `anthropic`)
- **Round 2 Packet SHA-256:** `afb8938c41a7278b406deba0f63d5d08aa6de8d4719cd3f6f1bc8db82d94797c`
- **Primary files read before consulting `draft2/fidelity-notes.md` or `draft2/trust-boundary.json`:** updated `Challenge.lean`, `SpecDefs.lean`, `SpecExport.lean`, `SpecExportCompC.lean`, `Sanity.lean`, `Verify.lean`, `axioms.out`, `fidelity-packet.json`, `backtranslation.json`, and `papers/odd-part-hooks-qu-zang-conjecture-fails/draft2/hughes-odd-part-hooks-qu-zang-conjecture-fails-draft2.tex`.

### 5.1 Independent Reading of the 6 Added Spec Definitions (Definitions 28–33)

28. `CompDEndpointAt (c : Nat) : Prop`: Pointwise base-sign predicate at a single complement `c` (zero bundled global `Hyp` struct):
    - `c = 0`: `True`.
    - Odd `1 <= c <= 19`: `b 20 (20 + c) < b 21 (20 + c)` (`D(20, 20 + c) < 0` at base `k = max(20, c + 1) = 20`, including `c = 1` where `b(20, 21) < b(21, 21)`).
    - Even `2 <= c <= 18` and even `20 <= c <= 662`: `b (c + 1) (c + c) <= b c (c + c)` (`D(c, 2c) >= 0` at base `k = c`).
    - Odd `21 <= c <= 663`: `b (c + 1) (c + 1 + c) < b (c + 2) (c + 1 + c)` (`D(c + 1, 2c + 1) < 0` at base `k = c + 1`).
    - `c >= 664`: `True` (no hypothesis at all, since `compD_even_endpoint` and `compD_odd_endpoint` prove every `c >= 664` unconditionally in the kernel).
29. `qodd (n : Nat) : Nat := (oddParts n).length`: Exact count `q(n) = |OddPart(n)|`, with `qodd 0 = 1`.
30. `Qsum (n : Nat) : Nat := ((List.range (n + 1)).map qodd).sum`: Exact partial sum `Q_1(n) = sum_{i=0}^n q(i)`, inclusive of `0` and `n` (`Qsum 0 = 1`).
31. `qWindow (M J : Nat) : Nat := ((List.range (J + 1)).map (fun j => qodd (M - j))).sum`: Exact truncated window `sum_{j=0}^J q(M - j)`. Whenever `J <= M` (enforced by `J + 32 <= M` in every theorem using `qWindow`), `M - j >= 32` never truncates.
32. `bdiff (h : Nat) (a : Nat -> Int) (n : Nat) : Int := if h <= n then a n - a (n - h) else a n`: Exact backward step-`h` difference `(Delta_h a)(n)` with zero extension below `0`; `if h <= n` guards `n - h` against `Nat` underflow, and `a n - a (n - h)` is signed `Int` subtraction.
33. `bdiffIter (h : Nat) : Nat -> (Nat -> Int) -> Nat -> Int`: Recursive `t`-fold iterate `Delta_h^t a` (`0 => a`, `t + 1 => bdiff h (bdiffIter h t a)`).

### 5.2 Independent Reading of the 14 Added Compared Theorems (Theorems 29–42)

| # | Lean Theorem (`Spec.*`) | Blind Reading of Kernel Statement | Source Statement (`draft2.tex`) | Assessment |
|---:|---|---|---|---|
| 29 | `Rrow_one_le_zero` | `∀ c, Rrow 1 c <= Rrow 0 (c + 1)` | §3.4 (`Nonnegativity of U`): `U(c) = R_0(c) - R_1(c - 1) >= 0` for all `c >= 1` | EXACT |
| 30 | `Rrow_odd_excess_le` | `∀ s, Rrow 0 (2*s + 1) <= Rrow 1 (2*s) + pcount s + Tcount s` | §3.4 (`The bound for odd c`): `U(2s + 1) <= p(s) + L(s)` (`L = T`, subtraction-free `Nat` form) | EXACT |
| 31 | `compD_odd_endpoint` | `∀ s >= 332, b (2*s + 2) (4*s + 3) < b (2*s + 3) (4*s + 3)` | §3.4 (`Boundary inequalities`): `D(2s + 2, 4s + 3) < 0` for `s >= 332` (`c >= 665`) | EXACT |
| 32 | `compD_even_endpoint` | `∀ s >= 332, b (2*s + 1) (4*s) <= b (2*s) (4*s)` | §3.4 (`Boundary inequalities`): `D(2s, 4s) >= 0` for `s >= 332` (`c >= 664`) | EXACT |
| 33 | `compD_odd_step` | `∀ odd c <= k, (b (k+2) (k+2+c) : Int) - b (k+3) (k+2+c) = b k (k+c) - b (k+1) (k+c) - pcount (c/2)` | §3.4 (`Monotonicity in k`): `D(k, k+c)` decreases by `p((c-1)/2)` under `k -> k+2` for odd `c <= k` (`c/2 = (c-1)/2`) | EXACT |
| 34 | `compD_even_step` | `∀ even c, 2 <= c <= k, (b (k+2) (k+2+c) : Int) - b (k+3) (k+2+c) = b k (k+c) - b (k+1) (k+c) + pcount (c/2)` | §3.4 (`Monotonicity in k`): `D(k, k+c)` increases by `p(c/2)` under `k -> k+2` for even `2 <= c <= k` | EXACT |
| 35 | `compD_of_endpoints` | `∀ even k >= 20, ∀ 1 <= c <= k, CompDEndpointAt c → (b k (k+c) < b (k+1) (k+c) ↔ c % 2 = 1)` | Thm `thm:compD` & §3.4 (`Lifting`): conditional lifting of `CompDEndpointAt c` to all even `k >= 20`, `1 <= c <= k` (unconditional for `c >= 664`) | EXACT |
| 36 | `compD_even_of_endpoints` | `∀ even k, ∀ even c, 2 <= c <= k, CompDEndpointAt c → b (k+1) (k+c) <= b k (k+c)` | Thm `thm:compD` pt 2: `D(k, k+c) >= 0` for even `k >= 2` and even `2 <= c <= k` from `CompDEndpointAt c` (`2 <= c <= k` forces `2 <= k`) | EXACT |
| 37 | `compD_diag_of_endpoints` | `∀ m >= 9, CompDEndpointAt (2*m + 1) → b (2*m + 2) (4*m + 3) < b (2*m + 3) (4*m + 3)` | Thm `thm:compD` pt 3: `D(k, 2k - 1) < 0` (`c_*(k) >= k - 1`) for even `k = 2m + 2 >= 20` from `CompDEndpointAt (k - 1)` (unconditional for `m >= 332`) | EXACT |
| 38 | `qodd_pos` | `∀ n, 0 < qodd n` | §2 & §3.5: `q(n) > 0` for all `n >= 0` | EXACT |
| 39 | `qodd_ratio_mono` | `∀ j m n, j + 32 <= m → m <= n → (∀ r, 33 <= r < n → q(r-1)*q(r+1) <= q(r)^2) → q(m-j)*q(n) <= q(n-j)*q(m)` | §3.5 (`Log-concavity`): `q(n-j)/q(n)` is nondecreasing in `n` for `n - j >= 32`, using log-concavity strictly on the minimal range `33 <= r < n` | EXACT |
| 40 | `compC_tail_neg` | `∀ k C M J n, 1 <= k → J + 32 <= M → M <= n → C*q(M) < qWindow M J → (∀ 33 <= r < n, LC r) → 2k(k+1)D(k,n) <= C*q(n) - Q_1(n) → b k n < b (k+1) n` | §3.5: pointwise tail negativity `D(k, n) < 0` for `n >= M` from ratio floor, bounded log-concavity `33 <= r < n`, and pointwise majorant at `n` | EXACT |
| 41 | `compC_neg_set` | `∀ k C M J c0 Nstar n, 1 <= k → J + 32 <= M → Nstar <= M → C*q(M) < qWindow M J → (∀ 33 <= r < n, LC r) → (M <= n → majorant at n) → (∀ m < M, prefix iff) → (b k n < b (k+1) n ↔ (k+1 <= n ∧ n <= k+c0 ∧ (n-k)%2=1) ∨ Nstar <= n)` | Thm `thm:compC-finite` & §3.5: exact pointwise classification of `Neg(k)` combining prefix `< M` and tail `>= M` (includes `n = k + 1` as in `1 <= c <= c°(k)`) | EXACT |
| 42 | `nonneg_of_bdiff_cert` | `∀ a h r B, 1 <= h → h <= B → (∀ n >= B, 0 <= Delta_h^r a n) → (∀ 1 <= t < r, ∀ B-h <= n < B, 0 <= Delta_h^t a n) → (∀ n < B, 0 <= a n) → ∀ n, 0 <= a n` | §3.5 (`The majorant certificate`): soundness of step-`h` backward-difference tail certificate (`h <= B` guards `B - h`) | EXACT |

### 5.3 Round 2 Sanity, Axiom, and Max-Lean Check

- All 6 new definitions have kernel-checked positive and negative tests in `Sanity.lean`, and all 14 new theorems have kernel-bound non-vacuity witnesses (with concrete kernel proofs `compDEndpointAt_one`, `compDEndpointAt_two`, `compDEndpointAt_665`, `dongJi_instance_33`, `dongJi_fails_32`, `compC_floor_33`, `compC_maj_30_33`, `compC_prefix_30`).
- All 42 `Spec.*` theorems in `axioms.out` depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `native_decide`, zero custom axioms.
- Max-Lean & Atomic-Hypothesis compliance is substantially strengthened: all universally quantified deductions of `thm:compD` (including `U >= 0`, `U(2s+1) <= p(s)+T(s)`, `c >= 664` endpoints, `k`-slopes, and pointwise lifting) and all exact deductions of `thm:compC-finite` (`qodd_ratio_mono`, `compC_tail_neg`, `compC_neg_set`, `nonneg_of_bdiff_cert`) are now pure-kernel Lean 4 theorems with minimal pointwise/prefix-bounded atomic hypotheses (zero bundled `Hyp` structs).

**Round 2 Blind Verdict: PASS (0 blocking REDs).**

---

## 6. Round 3 Independent Blind Reading: 37 Added Definitions and 27 Added Theorems

- **Round 3 Auditor:** `gemini-4-neon-xhigh` (`google` family, strictly disjoint from Spec/proof author `claude-opus-5-5` / `anthropic`)
- **Round 3 Canonical Packet SHA-256 (`lean_kernel.packet_sha256`):** `8f28df6e0db7fabfbf8e0a01a61711f408bb61d02e65b98aee135d6fd5fe6370` (raw pretty-printed `fidelity-packet.json` file SHA-256: `fbbfde4a9b7ee6f267ef560aef28f57a7f4ca27f016847e657ec6441b6268286`)
- **Primary files read before consulting `draft2/fidelity-notes.md`, `draft2/trust-boundary.json`, or prior `fidelity.json`/`audit.md`:** updated `Challenge.lean` (verified via `git diff` that all 33 prior definitions and 42 prior theorems are bit-for-bit untouched), `SpecDefsRec.lean`, `SpecDefsConv.lean`, `SpecDefsAsymp.lean`, `SpecExportRec.lean`, `SpecExportConv.lean`, `SpecExportGrid.lean`, `SpecExportAsymp.lean`, `Sanity.lean`, `Verify.lean`, `axioms.out`, `fidelity-packet.json`, `backtranslation.json` (`backtranslation.provenance.json`), `evidence/falsifier-record/verify_marked_positive.c`, and `papers/odd-part-hooks-qu-zang-conjecture-fails/draft2/hughes-odd-part-hooks-qu-zang-conjecture-fails-draft2.tex` + `numbers.gen.tex`.

### 6.1 Independent Reading of the 37 Added Spec Definitions (Definitions 34–70)

#### A. Endpoint Recurrences of `compute_img01_gmp` and `img01_eval` (`SpecDefsRec.lean`, Definitions 34–49)

34. `conv (f g : Nat -> Int) (n : Nat) : Int`: Exact discrete Cauchy product `sum_{i=0}^n f(i) * g(n - i)` over `List.range (n + 1)`; `n - i` never truncates.
35. `divX (a : Nat) (f : Nat -> Int) (n : Nat) : Int`: Sums `f (n - j * a)` over `j ∈ [0, floor(n/a)]`, exactly computing `[x^n] F(x)/(1 - x^a)` (the in-place ascending loop `f[n] += f[n - a]`) for `a >= 1` (`j * a <= n` never truncates; junk `a = 0` returns `f n` and is never passed by any caller).
36. `divXNeg (a : Nat) (f : Nat -> Int) (n : Nat) : Int`: Sums `(-1)^j f(n - j * a)` over `j ∈ [0, floor(n/a)]`, exactly computing `[x^n] F(x)/(1 + x^a)` (the in-place ascending loop `f[n] -= f[n - a]`) for `a >= 1` (sole caller `altArr` passes `m + 1 >= 1`).
37. `unitSer (n : Nat) : Int`: Formal power series unit `1` (`1` at `n = 0`, `0` for `n >= 1`).
38. `pArr (m n : Nat) : Int`: Applies `divX 1, ..., divX m` to `unitSer`, matching the `p_arr` loop in `verify_marked_positive.c` lines 192–197.
39. `altArr (m n : Nat) : Int`: Applies `divXNeg 1, ..., divXNeg m` to `unitSer`, matching the `alt_arr` loop in `verify_marked_positive.c` lines 192–197.
40. `oArr (s : Nat) : Int := (pArr s s - altArr s s) / 2`: Transcribes `O_arr[s]` (`verify_marked_positive.c` lines 201–205); `Int.ediv` by `2` is exact because `p(s) - alt(s) = 2(T(s) - 2F(s))` is always even.
41. `lArr (s : Nat) : Int`: `sum_{j=1}^s (tauL j : Int) * pArr s (s - j)`, transcribing `L_arr[s]` (`verify_marked_positive.c` lines 207–215; `1 <= j <= s` avoids truncation).
42. `doddL (N : Nat) : Nat`: Counts `d ∈ [1, N]` with `d % 2 == 1 && N % d == 0`, transcribing `d_odd[N]` (`d >= 1`, `doddL 0 = 0`).
43. `cArr (c : Nat) : Int`: `sum_{s=0}^{floor((c+1)/2)-1} pArr s s * doddL (c - 2*s)`, summing over all `s >= 0` with `2*s < c` (`c - 2*s >= 1` never truncates), transcribing `C_arr[c]` (`verify_marked_positive.c` lines 226–231).
44. `wArr (u n : Nat) : Int`: Applies `divX 1, divX 3, ..., divX (2*u - 1)` to `unitSer`, transcribing `W` (`verify_marked_positive.c` lines 255–260).
45. `invArr (l n : Nat) : Int`: Applies `divX 2, divX 4, ..., divX (2*l)` to `unitSer`, transcribing `inv_q2` (`verify_marked_positive.c` lines 268–275).
46. `sArr (u e n : Nat) : Int`: Sums `invArr l (n - 2*u*l)` over `l ∈ [0, n]` with `l % 2 = e ∧ 2*u*l <= n`, transcribing `S0`/`S1` (`verify_marked_positive.c` lines 269–281; `invArr` is supported on even indices so stepping by `2` in C agrees identically).
47. `rArr (ε c : Nat) : Int`: Sums over `u ∈ [1, c]` of `[2*u-1 <= c] conv (wArr u) (sArr u ε) (c - (2*u-1)) + [2*u <= c] conv (wArr u) (sArr u (1 - ε)) (c - 2*u)`, transcribing `R0_arr`/`R1_arr` (`verify_marked_positive.c` lines 283–296). For `ε ∈ {0, 1}` (enforced by `hε : ε ≤ 1` in `rArr_eq` and `H % 2` in `img01`), `1 - ε` flips parity without truncation.
48. `img01 (H c : Nat) : Int`: `cArr c + rArr (H % 2) c` plus for even `c`, `(H * pArr (c/2) (c/2) - 3 * lArr (c/2) + oArr (c/2)) / 2` (even `H`) or `((H + 1) * pArr (c/2) (c/2) - 3 * lArr (c/2) - oArr (c/2)) / 2` (odd `H`), matching `img01_eval` (`verify_marked_positive.c` lines 312–345) term for term (`Int.ediv` by `2` is exact since the numerator is always even).
49. `endpointCheck (c : Nat) : Bool`: Computable Boolean mirror of `CompDEndpointAt c` evaluating `img01` in place of `b` (reading `b (k+1) (k+c)` as `img01 (k+1) (c-1)`), matching lines 609–635 of `verify_marked_positive.c`; every `c - 1` branch has `c >= 1`.

#### B. Finite `q`-Pochhammer, Marked-Row Ratio, Majorant Convolution, and Even Grid (`SpecDefsRec.lean` + `SpecDefsConv.lean`, Definitions 50–61)

50. `mulOneMinus (a : Nat) (f : Nat -> Int) (n : Nat) : Int`: `f n - (if a <= n then f (n - a) else 0)`, exact `[x^n] (1 - x^a) F(x)` (`a <= n` guards `n - a`).
51. `qpoch (a d n : Nat) : Int`: `[Q^n] (Q^a; Q)_d = [Q^n] prod_{i < d} (1 - Q^{a+i})` by recursion on `d`.
52. `boxGen (h d n : Nat) : List (List Nat)`: Weakly decreasing lists of length `h` with entries in `{0, ..., d}` summing to `n` (partitions inside an `h × d` box).
53. `boxCount (h d n : Nat) : Int := ((boxGen h d n).length : Int)`: Coefficient `[Q^n] [h + d choose d]_Q` of the Gaussian binomial `G_{h,d}(Q)`.
54. `ratioNum (H A r n : Nat) : Int`: Coefficient `[q^n] (-1)^r q^{2d + r(r-1) + m_0 E} G_{h,d}(q^2) G_{r, d-r}(q^2)` with `d = A / 2`, `h = H - 1 - A`, `E = h + 1 + r`, `m_0 = 1` (even `A`) or `3` (odd `A`). Inside its sole caller `ratio` (`0 <= A < H`, `0 <= r <= A / 2`), all `Nat` subtractions are exact (`r * (r - 1) = 0` at `r = 0`; `n - shift` guarded by `shift <= n` and exact evenness).
55. `ratio (H n : Nat) : Int`: Double sum over `A < H`, `r <= A / 2` of `divX (2*(H - 1 - A + 1 + r)) (ratioNum H A r) n`, matching Equation `eq:marked-row` (`R_H(q) = B_H(q)/P(q)`) in `draft2.tex` lines 363–370 exactly (stride `2*(H - A + r) >= 2`).
56. `tFive : Nat -> Int := wArr 5`: `[q^n] T(q) = [q^n] prod_{s ∈ {1,3,5,7,9}} (1 - q^s)^{-1}`.
57. `qBig (n : Nat) : Nat`: Partitions of `n` into odd parts `>= 11`, i.e., `[q^n] P(q)/T(q)` (`qBig 0 = 1`).
58. `Vmaj (k C n : Nat) : Int`: `[q^n] V_k(q) = C * [n=0] - 1 - 2k(k+1)(ratio k n - ratio (k+1) n)`, exact match to `V_k(q) = C - (1 - q)^{-1} - 2K(R_k - R_{k+1})` (`draft2.tex` line 602).
59. `Gmaj (k C n : Nat) : Int := conv tFive (Vmaj k C) n`: Exact `[q^n] G(q)` for `G = T V_k`.
60. `gridArm (l d n : Nat) : Int`: Sums `conv (boxCount l d) (qpoch (v + 1) d) (n - d - (v + 1)*(l + 1))` over `v ∈ [0, n]` with `d + (v + 1)*(l + 1) <= n`. For `v > n`, `(v + 1)*(l + 1) > n` so no terms are missed; matches `[Q^n] Q^d [l+d choose d]_Q sum_{v >= 0} Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d` (`draft2.tex` lines 641–642 at `2v + 2`, `Q = x^2`).
61. `gridRef (l d n : Nat) : Int`: `if 1 <= n ∧ n % (l + d + 1) = 0 then 1 else 0`, exact `[Q^n] Q^{h'}/(1 - Q^{h'})` with `h' = l + d + 1 >= 1`.

#### C. Laurent Coefficients and Crossing Algebra (`SpecDefsAsymp.lean`, Definitions 62–70)

62. `binom (n k : Nat) : Nat`: Standard Pascal binomial coefficient `C(n, k)` (`binom n 0 = 1`, `binom 0 (k+1) = 0`).
63. `laurentA (H : Nat) : Rat`: `sum_{A=0}^{H-1} 1 / (2 * ((H - (A + 1) / 2 : Nat) : Rat))`. Since `(A + 1) / 2 = ceil(A/2) <= H / 2 < H` for `0 <= A < H`, `H - ceil(A/2) >= 1` never truncates and the `Rat` denominator is `>= 2`. Exact match to `A_H` in `draft2.tex` line 586.
64. `laurentE (H : Nat) : Rat := -((H : Rat) + laurentA H) / 2`: Exact match to `e_H = -(H + A_H)/2` (`draft2.tex` line 584).
65. `laurentF (H : Nat) : Rat := 1 + ((H * H - H * H / 4 : Nat) : Rat) / 6 - laurentA H / 12`: Exact match to `f_H = 1 + (H^2 - floor(H^2/4))/6 - A_H/12` (`draft2.tex` line 585; `H*H/4 <= H*H` never truncates).
66. `eqDa {α} [Lean.Grind.Field α] (s k : α) : α := s / (2 * (k * (k + 1)))`: Polymorphic `D_a = s/(2K)` of Eq. `eq:laurent`.
67. `eqDe {α} [Lean.Grind.Field α] (s k : α) : α := 1 / 2 - eqDa s k / 2`: Polymorphic `D_e = 1/2 - D_a/2` of Eq. `eq:laurent`.
68. `eqDf {α} [Lean.Grind.Field α] (s k : α) : α := -k / 4 - (3 + s) / 24 - eqDa s k / 12`: Polymorphic `D_f = -k/4 - (3 + s)/24 - D_a/12` of Eq. `eq:laurent`.
69. `Fk {α} [Lean.Grind.Field α] (k c y : α) : α := 1 - y - (k / 2 + 1 / 6) / (k * (k + 1) * y) - c / (k * (k + 1))`: Polymorphic model function `F_k(y)` of Theorem `thm:compC-asymp` (`c = 3/pi^2` in `ℝ`).
70. `y2 {α} [Lean.Grind.Field α] (k c : α) : α := 1 - 1 / (2 * k) + (1 / 12 - c) / (k * k)`: Polymorphic second-order root approximation `y_2(k)`.

Confirmed via Mathlib v4.35.0 source inspection that all 6 typeclasses (`Lean.Grind.Field`, `LE`, `LT`, `Std.IsLinearOrder`, `Std.LawfulOrderLT`, `Lean.Grind.OrderedRing`) have canonical global bridge instances for Mathlib's `ℝ` (`Field.toGrindField` in `Mathlib/Algebra/Field/Basic.lean:170`, `Std.IsLinearOrder` in `Mathlib/Order/Defs/LinearOrder.lean:88`, `Std.LawfulOrderLT` in `Mathlib/Order/Defs/PartialOrder.lean:53`, `Lean.Grind.OrderedRing` in `Mathlib/Algebra/Order/Ring/Defs.lean:84`), so every generic ordered-field theorem genuinely instantiates at `ℝ` with `c = 3/π²` (as well as `ℚ`, where concrete instances are kernel-checked in `Sanity.lean`).

### 6.2 Independent Reading of the 27 Added Compared Theorems (Theorems 43–69)

| # | Lean Theorem (`Spec.*`) | Blind Reading of Kernel Statement | Source Statement (`draft2.tex`) | Assessment |
|---:|---|---|---|---|
| 43 | `pArr_eq` | `∀ m s, s <= m → pArr m s = (pcount s : Int)` | §3.4 (`Lifting and the finite input`, line 551): `pArr` computes `p(s)` | EXACT |
| 44 | `altArr_eq` | `∀ s, altArr s s = p(s) - 2*(T(s) - 2*F(s))` (in `Int`) | §3.4 (line 551): `altArr` computes `sum (-1)^{ell(nu)} = p(s) - 2(T(s) - 2F(s))` | EXACT |
| 45 | `oArr_eq` | `∀ s, oArr s = (Tcount s : Int) - 2 * (Fcount s : Int)` | §3.4 (line 550–551): `oArr` computes `O(s) = T(s) - 2F(s)` | EXACT |
| 46 | `lArr_eq` | `∀ s, lArr s = (Tcount s : Int)` | §3.4 (line 550–551): `lArr` computes `L(s) = T(s)` | EXACT |
| 47 | `cArr_eq` | `∀ c, cArr c = (Ccount c : Int)` | §3.4 (line 550–551): `cArr` computes `C(c)` | EXACT |
| 48 | `rArr_eq` | `∀ ε c, ε <= 1 → rArr ε c = (Rrow ε c : Int)` | §3.4 (line 550–551): `rArr` computes `R_ε(c)` for `ε ∈ {0, 1}` | EXACT |
| 49 | `img01_eq` | `∀ H c, max c 1 <= H → img01 H c = (b H (H + c) : Int)` | §3.4 (line 551): `img01(H, c) = b(H, H + c)` for `H >= max(c, 1)` | EXACT |
| 50 | `endpointCheck_iff` | `∀ c, endpointCheck c = true ↔ CompDEndpointAt c` | §3.4 (line 551): verifier finite test at `c` is equivalent to `CompDEndpointAt c` | EXACT |
| 51 | `compD_endpoint_le19` | `∀ c, c <= 19 → CompDEndpointAt c` | §3.4 (line 551–552): kernel proves endpoint signs for every `c <= 19`, reducing external input to `20 <= c <= 663` (644 signs) | EXACT |
| 52 | `b_eq_conv_ratio` | `∀ H n, 1 <= H → (b H n : Int) = conv qodd (ratio H) n` | §3.2 Eq. `eq:marked-row` & §3.5 (line 619): `B_H = P R_H` coefficientwise for `H >= 1` | EXACT |
| 53 | `qodd_eq_conv_qBig` | `∀ n, (qodd n : Int) = conv qBig tFive n` | §3.5 (line 619): `P = (P/T) T` coefficientwise | EXACT |
| 54 | `conv_qBig_Gmaj` | `∀ k C n, 1 <= k → conv qBig (Gmaj k C) n = C*q(n) - Q_1(n) - 2k(k+1)*(b k n - b (k+1) n)` | §3.5 (line 619): `[q^n] (P/T) G = C q(n) - Q_1(n) - 2K D(k, n)` | EXACT |
| 55 | `compC_maj_of_Gmaj` | `∀ k C n, 1 <= k → (∀ m <= n, 0 <= Gmaj k C m) → 2k(k+1)*(b k n - b (k+1) n) <= C*q(n) - Q_1(n)` | §3.5 (line 619): derives exact `hmaj` bound at `n` from `G >= 0` on `[0, n]` (feeds directly into `compC_tail_neg` / `compC_neg_set`) | EXACT |
| 56 | `beta_sum` | `∀ h d, sum_{r=0}^d (-1)^r C(h+d, d) C(d, r) / (h + 1 + r) = 1 / (h + d + 1)` (in `Rat`) | §3.5 (line 582, 675): Beta-integral binomial cancellation (dividing by 2 gives `1/(2h')`) | EXACT |
| 57 | `alt_binom_pow` | `∀ d j, j < d → sum_{r=0}^d (-1)^r C(d, r) r^j = 0` (in `Int`) | §3.5 (line 582, 675): vanishing of `sum (-1)^r C(d, r) r^j` for `j < d` | EXACT |
| 58 | `grid_collapse` | `∀ l d n, gridArm l d n = gridRef l d n` (in `Int`) | §3.5 (line 642, 675): even-grid collapse to `Q^{h'}/(1 - Q^{h'})` coefficientwise | EXACT |
| 59 | `laurent_Da` | `∀ k >= 1, laurentA k - laurentA (k + 1) = eqDa ((-1)^k) k` (in `Rat`) | §3.5 Eq. `eq:laurent` (line 588–592, 675): `A_k - A_{k+1} = D_a` | EXACT |
| 60 | `laurent_De` | `∀ k >= 1, laurentE k - laurentE (k + 1) = eqDe ((-1)^k) k` (in `Rat`) | §3.5 Eq. `eq:laurent` (line 588–592, 675): `e_k - e_{k+1} = D_e` | EXACT |
| 61 | `laurent_Df` | `∀ k >= 1, laurentF k - laurentF (k + 1) = eqDf ((-1)^k) k` (in `Rat`) | §3.5 Eq. `eq:laurent` (line 588–593, 675): `f_k - f_{k+1} = D_f` | EXACT |
| 62 | `Fk_quadratic` | Over any ordered field `α`: `0 < k → y != 0 → K y F_k(y) = -(K y^2 - (K - c) y + k/2 + 1/6)` | §3.5 (line 661): quadratic characterization of `F_k(y) = 0` | EXACT |
| 63 | `Fk_half_pos` | Over any ordered field `α`: `3 <= k → 0 <= c <= 1 → 0 < F_k(1/2)` | §3.5 (line 661): `F_k(1/2) > 0` (stronger `3 <= k` covers `k >= 5`; `0 <= c <= 1` covers `c = 3/pi^2`) | EXACT |
| 64 | `Fk_slope` | Over any ordered field `α`: `4 <= k → 1/2 <= y <= y' → (y' - y)/2 <= F_k(y) - F_k(y')` | §3.5 (line 661): slope `<= -1/2` on `[1/2, infty)` (stronger `4 <= k` covers `k >= 5`; `c` cancels identically) | EXACT |
| 65 | `Fk_y2` | Over any ordered field `α`: `2 <= k → 0 <= c <= 1 → 144 k^3 K y_2 F_k(y_2) = -((36 - 72c)k^2 + (132c - 11)k + 144c^2 - 24c + 1)` | §3.5 (line 661): exact residual behind `y_0(k) = y_2(k) + O(k^{-3})` (independently verified symbolically) | EXACT |
| 66 | `Fk_y2_small` | Over any ordered field `α`: `5 <= k → 0 <= c <= 1 → -1/k^3 <= F_k(y_2) <= 1/k^3` | §3.5 (line 661): `|F_k(y_2)| <= k^{-3}` for `k >= 5` | EXACT |
| 67 | `root_near_y2` | Over any ordered field `α`: `5 <= k → 0 <= c <= 1 → 1/2 <= y → F_k(y) = 0 → y_2 - 2/k^3 <= y <= y_2 + 2/k^3` | §3.5 (line 661): places any root `y >= 1/2` within `2k^{-3}` of `y_2(k)` (manuscript does not overclaim IVT root existence in Lean) | EXACT |
| 68 | `nstar_coeff` | Over any ordered field `α`: `0 < k → ((k+1)/k) y_2^2 = 1 - (7/12 + 2c)/k^2 + (1/3 - c)/k^3 + (c^2 + 5c/6 - 11/144)/k^4 + (c^2 - c/6 + 1/144)/k^5` | §3.5 (line 666): exact expansion of `(1 + 1/k) y_2^2` giving `7/12 + 6/pi^2` at `c = 3/pi^2` (independently verified symbolically) | EXACT |
| 69 | `crossing_main` | Over any ordered field `α`: `0 < k → y != 0 → 2*(D_a(-1,k)*(K y + 1/2 + c) + D_e(-1,k) + D_f(-1,k)/(K y)) = F_k(y) + 1/(12 K^2 y)` | §3.5 (line 659): exact odd-`k` (`s = -1`) crossing substitution identity (independently verified symbolically) | EXACT |

### 6.3 Round 3 Footgun, Sanity, Axiom, and Max-Lean Check

- **Footguns (103 total: 53 prior + 50 new):** Every new `HDiv.hDiv` over `Lean.Grind.Field α` is called only in ordered-field (char 0) theorems with explicit positivity/nonvanishing guards (`0 < k`, `y != 0`, `1/2 <= y`, or `y2 k c > 0` from `2 <= k, 0 <= c <= 1`). Every `Rat` division has explicit nonzero denominator (`>= 1` in `beta_sum`, `>= 2` in `laurentA`, constant `2, 6, 12` in `laurentE/F`). Every `Int` division by `2` (`oArr`, `img01`) divides a provably even numerator. Every `Nat` division (`divX`, `divXNeg`, `cArr`, `img01`, `laurentA`, `laurentF`, `ratio`, `ratioNum`) is exact floor division with nonzero divisor on every caller domain. Every `Nat` subtraction is explicitly guarded by range bounds, `if` guards, or theorem hypotheses (`hε : ε ≤ 1` on `rArr`, `0 <= A < H` and `r <= A/2` inside `ratio`, `r * (r - 1) = 0` at `r = 0`). Zero accidental truncations or division-by-zero traps.
- **Sanity & non-vacuity (`Sanity.lean`):** All 70 custom Spec definitions have `>= 2` kernel-checked (`decide +kernel`) positive and negative tests. Every one of the 27 new theorems has an exact kernel-bound non-vacuity witness (`*_nonvacuous`), including `root_near_y2_nonvacuous` witnessed by the exact rational root `(k, c, y) = (5, 1/27, 9/10)` over `ℚ`, plus concrete kernel instances (`beta_sum_instance`, `crossing_main_instance`, `img01_eq_instance`).
- **Axioms (`axioms.out` / `Verify.lean`):** All 69 `Spec.*` theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`; zero `sorryAx`, zero `native_decide`, zero custom axioms.
- **Max-Lean & Remaining Trust Boundary:**
  - `thm:compD` (`U1`): Now reduced to ONLY the 644 finite endpoint signs `20 <= c <= 663` (evaluated via `verify_marked_positive.c`, whose exact recurrences and endpoint test are now proved sound in Lean via `pArr_eq`..`endpointCheck_iff`, with `c <= 19` evaluated inside the kernel via `compD_endpoint_le19`).
  - `thm:compC-finite` (`U2`): Now includes pure-kernel proofs of `B_H = P R_H`, `P = (P/T) T`, `(P/T) G = P V_k`, and `G >= 0 => majorant` (`b_eq_conv_ratio`..`compC_maj_of_Gmaj`), leaving only the external exact computations (step-315 certificates on `G`, `M = 30,000` prefix and ratio floor) and the cited external theorem (Dong–Ji 2024 log-concavity of `q(n)` for `n >= 33`).
  - `thm:compC-asymp` (`U3`): Now includes pure-kernel proofs of all 14 exact finite/algebraic identities (`beta_sum`, `alt_binom_pow`, `grid_collapse`, `laurent_Da/De/Df`, `Fk_quadratic`..`crossing_main`), leaving only the written analytic transfer (Taylor expansion, Cauchy arm estimates, major/minor circle-method arcs, IVT root existence) and Dong–Ji (2024) Bessel asymptotics.

**Round 3 Blind Verdict: PASS (0 blocking REDs).**

---

## 7. Round 4 Independent Blind Reading: 18 Added Definitions and 8 Added Theorems

- **Round 4 Auditor:** `gemini-4-neon-xhigh` (`google` family, strictly disjoint from Spec/proof author `claude-opus-5-5` / `anthropic`)
- **Round 4 Canonical Packet SHA-256 (`kernel_fidelity.packet_sha256`):** `fe3a4988a5d98f9756bdc6cd06d4dc1a57b99b76e42978bd1e9d8e1bd213a45d` (raw pretty-printed `fidelity-packet.json` file SHA-256: `ad8c836bc1020d199ad23f4b73897c680e2d33e24c26114a1334b79fed9b1d50`)
- **Primary files read before consulting `draft2/fidelity-notes.md`, `draft2/trust-boundary.json`, `draft2/audit-r4.md`, or prior `fidelity.json`/`audit.md`:** updated `Challenge.lean` (verified via `git diff` that all 70 prior definitions and 69 prior theorems are bit-for-bit untouched; only 170 lines appended), `SpecDefsTail.lean`, `CompCTail.lean`, `SpecExportTail.lean`, `Sanity.lean`, `Verify.lean`, `axioms.out`, `fidelity-packet.json`, `backtranslation.json` (`backtranslation.provenance.json`), `evidence/replay/tail_checks_lean_defs.py`, `evidence/replay/tail_checks_lean_defs.log`, `evidence/replay/replay_falsifier_record.log`, and `papers/odd-part-hooks-qu-zang-conjecture-fails/draft2/hughes-odd-part-hooks-qu-zang-conjecture-fails-draft2.tex`.

### 7.1 Independent Reading of the 18 Added Spec Definitions (Definitions 71–88, `SpecDefsTail.lean`)

71. `Gser (u k C n : Nat) : Int := conv (wArr u) (Vmaj k C) n`: Coefficient `[x^n] G_u(x)` where `G_u = T_u V_k` and `T_u = prod_{t < u} (1 - x^{2t+1})^{-1}` (`wArr u`). At `u = 5`, `wArr 5 = tFive`, so `Gser 5 = Gmaj` definitionally. Exact match to `draft2.tex` lines 609–610.
72. `tailGeo (s h n : Nat) : Int := if n < h ∧ n % s = 0 then 1 else 0`: Coefficient `[x^n] (1 - x^h)/(1 - x^s) = sum_{t < h/s} x^{ts}` whenever `1 <= s` and `s | h`. Every caller (`tailPoly`) passes `s = 2*t + 1 >= 1`, so modulo by `0` never occurs.
73. `tailPoly (u h : Nat) : Nat -> Int`: Left fold of `conv (tailGeo (2*t + 1) h)` over `t ∈ [0, u - 1]` starting from `unitSer`, giving `[x^n] B_{u,h}(x)` where `B_{u,h} = prod_{t < u} (1 - x^h)/(1 - x^{2t+1})`. Has degree `<= u*(h - 1)` (strictly `< u*h` for `u >= 1`), and at `(u, h) = (5, 315)` equals the polynomial `B(q)` of `draft2.tex` line 603.
74. `tailDenoms (k : Nat) : List Nat := 1 :: (List.range (k + 1)).map (fun t => 2 * (t + 1))`: The list `[1, 2, 4, ..., 2*(k + 1)]` of denominators `1 - x^s` appearing in `V_k = C - (1 - x)^{-1} - 2k(k+1)(R_k - R_{k+1})`. Every entry is `>= 1`, and for `H ∈ {k, k + 1}`, `0 <= A < H`, `0 <= r <= floor(A/2)`, `2*(H - A + r) ∈ {2, 4, ..., 2*(k + 1)}`. Exact match to `draft2.tex` line 604.
75. `tailNumAt (H s n : Nat) : Int`: Double sum over `A ∈ [0, H - 1]` and `r ∈ [0, floor(A/2)]` of `if 2 * (H - 1 - A + 1 + r) = s then ratioNum H A r n else 0`. Groups the unreduced numerators `N_{A,r}` of `R_H` by their denominator `1 - x^s`. Inside the nonempty range (`0 <= A < H`), `H - 1 - A` never truncates, and `A / 2` is exact floor division.
76. `tailNum (k s n : Nat) : Int := (if s = 1 then -unitSer n else 0) - 2 * (k : Int) * ((k : Int) + 1) * (tailNumAt k s n - tailNumAt (k + 1) s n)`: Coefficient `[x^n] rho_s(x)` in the exact decomposition `V_k = C + sum_{s ∈ tailDenoms k} rho_s(x)/(1 - x^s)` (taking `H_V = C` and unreduced numerators, matching `draft2.tex` lines 603–604). For `s = 1`, `tailNumAt H 1 n = 0` so `rho_1 = -1`.
77. `tailTermDeg (H A r : Nat) : Nat := 2*(A/2) + r*(r - 1) + (if A % 2 = 0 then 1 else 3)*(H - 1 - A + 1 + r) + 2*((H - 1 - A)*(A/2) + r*(A/2 - r))`: Exact upper degree bound of `ratioNum H A r`, matching shift `off` plus `2*(h*d + r*(d - r))` from `conv (boxCount h d) (boxCount r (d - r))` at `(n - off)/2`. Within its sole caller `tailNumDeg` (`0 <= A < H`, `0 <= r <= A/2`), every `Nat` subtraction is non-truncating (`0 * (0 - 1) = 0` at `r = 0`).
78. `tailNumDeg (k : Nat) : Nat`: Maximum of `tailTermDeg (k + e) A r` over `e ∈ {0, 1}`, `A < k + e`, `r <= A/2` (default `0`). Since `e = 1, A = 0, r = 0` gives `tailTermDeg (k + 1) 0 0 >= 1 >= 0`, every `rho_s` (including `rho_1 = -unitSer` of degree `0`) vanishes strictly beyond `tailNumDeg k`, so `B_{u,h} rho_s` vanishes from `u*h + tailNumDeg k` on (for `u >= 1, h >= 1`). Verified against `Sanity.tailNumDeg_pos_def`: `[9, 18, 29, 43, 60, 79, 101, 126]` for `k = 3, 5, ..., 17`, so `5*315 + tailNumDeg k <= 1701 < 1890 <= b` for all eight certified values of `k`.
79. `tailComp (u h k s : Nat) : Nat -> Int := divX h (divX s (conv (tailPoly u h) (tailNum k s)))`: Coefficient `g_s(n) = [x^n] B_{u,h} rho_s / ((1 - x^s)(1 - x^h))`. Exact match to `g_m` in `draft2.tex` line 607.
80. `tailCompSum (u h k n : Nat) : Int := ((tailDenoms k).map (fun s => tailComp u h k s n)).sum`: Sum `sum_s g_s(n)` over `s ∈ tailDenoms k`.
81. `tailPer (h s : Nat) : Nat := s / Nat.gcd s h`: Residual period `p_s = s / gcd(s, h)`. For every `s ∈ tailDenoms k`, `s >= 1`, so `gcd(s, h) >= 1` divides `s`, the `Nat` division is exact, and `p_s >= 1`. Exact match to `draft2.tex` line 612.
82. `tailScale (h k : Nat) : Nat := (tailDenoms k).foldr (fun s acc => Nat.lcm (tailPer h s) acc) 1`: Common scale `P_h = lcm_{s ∈ tailDenoms k} p_s >= 1`. Matches `P_lcm` of `verify_thm31_certs.c` across all eight `k = 3, 5, ..., 17` (`[8, 8, 16, 16, 176, 2288, 4576, 77792]`). Exact match to `draft2.tex` line 613.
83. `tailDelta (u h k B s i : Nat) : Int := tailComp u h k s (B + i + h * tailPer h s) - tailComp u h k s (B + i)`: One-period increment `delta_s(i) = g_s(B + i + p_s h) - g_s(B + i)` in `Int`. Exact match to `draft2.tex` line 612.
84. `tailSlope (u h k B i : Nat) : Int`: Sum over `s ∈ tailDenoms k` of `((tailScale h k / tailPer h s : Nat) : Int) * tailDelta u h k B s i`, i.e., `sigma_i = sum_s (P_h / p_s) delta_s(i)`. Since `tailPer h s >= 1` divides `tailScale h k` for every `s ∈ tailDenoms k`, the `Nat` division is exact. Exact match to `draft2.tex` line 618.
85. `tailPhi (u h k B s i j : Nat) : Int := (tailScale h k : Int) * tailComp u h k s (B + i + h * j) - (j : Int) * ((tailScale h k / tailPer h s : Nat) : Int) * tailDelta u h k B s i`: Periodic part `phi_{s,i}(j) = P_h g_s(B + i + jh) - j (P_h / p_s) delta_s(i)`. For every `s ∈ tailDenoms k` (the only values passed by `tailPhiSum` and `tailMin`), `tailScale h k / tailPer h s` is exact. Exact match to `draft2.tex` line 618.
86. `tailPhiSum (u h k B i j : Nat) : Int`: Sum over `s ∈ tailDenoms k` of `tailPhi u h k B s i (j % tailPer h s)`. Since `tailPer h s >= 1` on `tailDenoms k`, `j % tailPer h s` never divides by `0`. Exact match to `draft2.tex` line 616.
87. `minUpTo (f : Nat -> Int) (p : Nat) : Int := ((List.range p).map f).foldl min (f 0)`: Exact minimum `min_{0 <= j < p} f(j)` for `p >= 1` (fallback `f 0` at `p = 0`, never triggered by `tailMin` since `tailPer h s >= 1`).
88. `tailMin (u h k C B i : Nat) : Int := (tailScale h k : Int) * (C : Int) * divX h (tailPoly u h) (B + i) + ((tailDenoms k).map (fun s => minUpTo (tailPhi u h k B s i) (tailPer h s))).sum`: Certified lower bound `P_h C [x^{B+i}] B_{u,h}/(1 - x^h) + sum_s min_{0 <= j < p_s} phi_{s,i}(j)` at residue `i`. Independently cross-checked: `tail_checks_lean_defs.log` reproduces the exact `min_scaled_diff` of `verify_thm31_certs.c` (`replay_falsifier_record.log`) digit for digit at all eight `k = 3, 5, ..., 17`. Exact match to `draft2.tex` line 620.

### 7.2 Independent Reading of the 8 Added Compared Theorems (Theorems 70–77, `SpecExportTail.lean`)

| # | Lean Theorem (`Spec.*`) | Blind Reading of Kernel Statement | Source Statement (`draft2.tex`) | Assessment |
|---:|---|---|---|---|
| 70 | `Gser_five` | `Gser 5 = Gmaj` (function equality `Nat -> Nat -> Nat -> Int`) | §3.5 (line 610): `Gser_five` identifies `T_5 V_k` with `G = T V_k` | EXACT |
| 71 | `tail_decomp` | `∀ u h k C n, 1 <= u → 1 <= h → (∀ t < u, h % (2*t+1) = 0) → bdiffIter h (u-1) (Gser u k C) n = C * divX h (tailPoly u h) n + tailCompSum u h k n` | §3.5 (lines 605–609): `Delta_h^{u-1} G_u = C B_{u,h}/(1 - x^h) + sum_s g_s` for `T_u` and any `h` divisible by `1, 3, ..., 2u-1` | EXACT |
| 72 | `tail_residue` | `∀ u h k C B i j, 1 <= u → 1 <= h → (∀ t < u, h % (2*t+1) = 0) → u*h + tailNumDeg k <= B → P_h * Delta_h^{u-1} G_u(B+i+h*j) = P_h * C * divX h (tailPoly u h) (B+i) + tailPhiSum u h k B i j + j * tailSlope u h k B i` | §3.5 (lines 614–619): residue form for `b >= u*h + max_m deg rho_m` (holds for all `i, j >= 0`, slightly more general than `i < h`) | EXACT |
| 73 | `tail_decomp_Gmaj` | `∀ k C n, bdiffIter 315 4 (Gmaj k C) n = C * divX 315 (tailPoly 5 315) n + tailCompSum 5 315 k n` | §3.5 (lines 605–610): specialization of `tail_decomp` for `G` at `h = 315` | EXACT |
| 74 | `tail_residue_Gmaj` | `∀ k C B i j, 5*315 + tailNumDeg k <= B → P_315 * Delta_315^4 G(B+i+315*j) = P_315 * C * divX 315 (tailPoly 5 315) (B+i) + tailPhiSum 5 315 k B i j + j * tailSlope 5 315 k B i` | §3.5 (lines 614–619): specialization of `tail_residue` for `G` at `h = 315` | EXACT |
| 75 | `htail_of_tail_checks` | `∀ u h k C B, 1 <= u → 1 <= h → (∀ t < u, h % (2*t+1) = 0) → u*h + tailNumDeg k <= B → (∀ i < h, tailSlope u h k B i = 0) → (∀ i < h, 0 <= tailMin u h k C B i) → ∀ n >= B, 0 <= bdiffIter h (u-1) (Gser u k C) n` | §3.5 (line 620): derives `Delta_h^{u-1} G_u(n) >= 0` for all `n >= B` (exact `htail` hypothesis of `nonneg_of_bdiff_cert`) from the finite residue checks | EXACT |
| 76 | `Gser_nonneg_of_tail_checks` | Same hypotheses plus boundary block (`1 <= t < u-1`, `B - h <= m < B`, `0 <= Delta_h^t G_u(m)`) and prefix (`m < B`, `0 <= G_u(m)`) `→ ∀ n, 0 <= Gser u k C n` | §3.5 (line 622): chains `htail_of_tail_checks` with `nonneg_of_bdiff_cert` to prove `[q^n] G_u >= 0` for all `n >= 0` | EXACT |
| 77 | `compC_maj_of_tail_checks` | Same hypotheses plus `1 <= k` `→ 2*k*(k+1)*(b k n - b (k+1) n) <= C*q(n) - Q_1(n)` | §3.5 (line 624): end-to-end derivation of the majorant bound (`hmaj` of `compC_tail_neg` / `compC_neg_set`) directly from the finite residue, boundary, and prefix checks | EXACT |

### 7.3 Round 4 Footgun, Sanity, Axiom, and Max-Lean Check

- **Footguns (124 total: 103 prior + 21 new):**
  - Every new `HMod.hMod at Nat` is either modulo `2` (`tailTermDeg`), modulo `2*t + 1 >= 1` (`tailGeo` via `tailPoly`, and `hdiv` in `tail_decomp`, `tail_residue`, `htail_of_tail_checks`, `Gser_nonneg_of_tail_checks`, `compC_maj_of_tail_checks`), or modulo `tailPer h s >= 1` on `s ∈ tailDenoms k` (`tailPhiSum`). Zero modulo-by-zero traps.
  - Every new `HDiv.hDiv at Nat` is either floor division by `2` (`tailNumAt`, `tailNumDeg`, `tailTermDeg`), exact division `s / gcd(s, h)` on `s >= 1` (`tailPer`), or exact division `tailScale h k / tailPer h s` on `s ∈ tailDenoms k` where `tailPer h s >= 1` divides `tailScale h k` (`tailSlope`, `tailPhi`). Zero unintended truncation or division-by-zero traps.
  - Every new `HSub.hSub at Nat` is explicitly guarded: `H - 1 - A` on `0 <= A < H` (`tailNumAt`, `tailTermDeg`), `r * (r - 1)` vanishing at `r = 0` and `A/2 - r` on `r <= A/2` (`tailTermDeg`), `u - 1` guarded by `1 <= u` (`tail_decomp`, `tail_residue`, `htail_of_tail_checks`, `Gser_nonneg_of_tail_checks`, `compC_maj_of_tail_checks`), and `B - h` guarded by `1 <= u` and `u*h + tailNumDeg k <= B` (`Gser_nonneg_of_tail_checks`, `compC_maj_of_tail_checks`). Zero accidental truncations.
- **Sanity & non-vacuity (`Sanity.lean`):** All 88 custom Spec definitions (including all 18 Round 4 definitions) have kernel-checked (`decide +kernel`) positive and negative tests. Every one of the 8 new theorems has an exact kernel-bound non-vacuity witness (`*_nonvacuous`) or concrete check (`Gser_five_def`), plus concrete instances (`tail_decomp_instance`, `tail_residue_instance`, `tail_decomp_Gmaj_instance`, `tail_cert_shape_instance`) and kernel evaluation of `tailNumDeg` and `tailScale 315` across all eight certified `k = 3, 5, ..., 17`.
- **Axioms (`axioms.out` / `Verify.lean`):** All 77 `Spec.*` theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`Gser_five` depends on zero axioms); zero `sorryAx`, zero `native_decide`, zero custom axioms.
- **Max-Lean & Remaining Trust Boundary:**
  - `thm:compC-finite` (`U2`): The periodic-residue extension from the finite residue checks (`hslope`, `hmin`) to universal fourth-difference nonnegativity (`htail`), chained through `nonneg_of_bdiff_cert` to `G >= 0` and the majorant `2k(k+1)D(k,n) <= C q(n) - Q_1(n)`, is now completely proved in the Lean 4 kernel (`Gser_five` through `compC_maj_of_tail_checks`) with zero bundled `Hyp` structs. The external trust boundary for `thm:compC-finite` is reduced strictly to exact finite evaluations (`verify_thm31_certs.c` / `tail_checks_lean_defs.py` / `compute.py`: the residue, boundary, and prefix checks on `G`, the ratio floor, and the prefix `n < 30000`) plus the single cited external theorem (Dong–Ji 2024 log-concavity of `q(n)` for `n >= 33`).
  - `thm:compD` (`U1`) and `thm:compC-asymp` (`U3`): Unchanged from Round 3.

**Round 4 Blind Verdict: PASS (0 blocking REDs).**
