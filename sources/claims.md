# Canonical Informal Statements and Claim Ledger: `OddPartHooksQuZangConjectureFails` (`odd-part-hooks-qu-zang-conjecture-fails`)

This document states the exact informal mathematics formalized and compared in
`Challenge.lean` / `Solution.lean` / `comparator.json` for *Refuting Qu-Zang Conjecture 1.7 on
Odd-Part Partition Hooks: Exact Failure Bands, Complement Laws, and Crossings* (`83` compared
theorems audited in `OddPartHooksQuZangConjectureFails/Verify.lean` across `69` `.lean` files,
`53,000` lines total — `67` `.lean` source files hashed in `sources_sha256`, plus `Challenge.lean`
and `Solution.lean`; `90` frozen public packet definitions; `300` named sanity theorems in
`OddPartHooksQuZangConjectureFails/Sanity.lean` covering affirmative/negative definition tests,
mutant rejections, concrete instances, and kernel-bound non-vacuity witnesses for all `78/78`
kernel binder-bearing compared theorems, with `5/83` compared theorems kernel binder-free; `0`
`sorry` in the proof library, `0` `native_decide`, standard axioms `{propext, Classical.choice,
Quot.sound}` only across all `83/83` compared declarations), proving `12` of `13` main results and
`10` of `11` abstract claims unconditionally inside the pure Lean 4 kernel (`83` of `84` claims in
this ledger exact in Lean; `1` outside-Lean barrier `U01` for the concrete six-case odd-`k`
negative-set evaluations of Theorem `thm:compC-finite`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

---

## 1. Core Definitions (All 90 Frozen Public Declarations in `OddPartHooksQuZangConjectureFails.Spec`)

### 1.1. Core Odd-Part Partition Hooks, Conjecture 1.7, & Band Table (9 declarations)

- **`gen (f n m : Nat) : List (List Nat)`**: Structural recursion on fuel `f`: returns `[[]]` when `n = 0`, `[]` when `f = 0` and `n > 0`, and otherwise enumerates odd `a` in `1 .. min n m` prepending `a` to `gen (f - 1) (n - a) a` (with `f ≥ n`, all odd-part partitions of `n` with parts `≤ m` as weakly decreasing lists).
- **`oddParts (n : Nat) : List (List Nat)`**: `gen n n n`, the explicit list `OddPart(n)` of all partitions of `n` into odd parts.
- **`conj (l : List Nat) (j : Nat) : Nat`**: `(l.filter (fun a => decide (j ≤ a))).length`, the conjugate part `λ'_j = #{i : λ_i ≥ j}`.
- **`hook (l : List Nat) (i j : Nat) : Nat`**: `(l.getD (i - 1) 0 - j) + (conj l j - i) + 1`, the 1-indexed hook length `h(i, j) = (λ_i - j) + (λ'_j - i) + 1` in `Nat` (exact for cells `(i, j) ∈ cells l`).
- **`cells (l : List Nat) : List (Nat × Nat)`**: Explicit list of 1-indexed Young-diagram cells `(i, j)` with `1 ≤ i ≤ l.length` and `1 ≤ j ≤ l.getD (i - 1) 0`.
- **`hooks (l : List Nat) : List Nat`**: `(cells l).map (fun c => hook l c.1 c.2)`, the multiset (as a list) of hook lengths of `l`.
- **`b (k n : Nat) : Nat`**: `((oddParts n).map (fun l => (hooks l).count k)).sum`, the total number `b(k, n)` (Singh-Barman and Qu-Zang's `b_{2,k}(n)`) of cells of hook length `k` across all odd-part partitions of `n`.
- **`Conjecture17 : Prop`**: `∀ k n : Nat, k % 2 = 0 → 8 ≤ k → n ≠ k + 1 → b (k + 1) n ≤ b k n` (Qu-Zang Conjecture 1.7).
- **`cmax : Nat → Nat`**: Explicit lookup table giving the band ends for even `8 ≤ k ≤ 60`: `8 ↦ 0`, `10 ↦ 5`, `12 ↦ 7`, `14 ↦ 9`, `16 ↦ 13`, `18 ↦ 15`, `20 ↦ 19`, `22 ↦ 21`, `24 ↦ 25`, `26 ↦ 29`, `28 ↦ 33`, `30 ↦ 39`, `32 ↦ 43`, `34 ↦ 47`, `36 ↦ 53`, `38 ↦ 57`, `40 ↦ 63`, `42 ↦ 69`, `44 ↦ 75`, `46 ↦ 81`, `48 ↦ 87`, `50 ↦ 93`, `52 ↦ 99`, `54 ↦ 107`, `56 ↦ 113`, `58 ↦ 121`, `60 ↦ 129`, and `0` on all other inputs.

### 1.2. Unrestricted Partitions, Fixed-Complement Terms, Divisors, & Outside-Cell Complements (18 declarations)

- **`partsGen (f n m : Nat) : List (List Nat)`**: Structural recursion on fuel `f` enumerating weakly decreasing partitions of `n` into positive parts `≤ m` (exact for `f ≥ n`).
- **`allParts (s : Nat) : List (List Nat)`**: `partsGen s s s`, the explicit list of all unrestricted partitions of `s`.
- **`pcount (s : Nat) : Nat`**: `(allParts s).length`, the unrestricted partition function `p(s)`.
- **`Tcount (s : Nat) : Nat`**: `((allParts s).map List.length).sum`, total number of parts `T(s)` across all partitions of `s`.
- **`Fcount (s : Nat) : Nat`**: `((allParts s).map (fun ν => ν.length / 2)).sum`, `F(s) = ∑_{ν ⊢ s} ⌊ℓ(ν)/2⌋`.
- **`Plin (H c : Nat) : Int`**: `((allParts (c / 2)).map (fun ν => ((H : Int) + 1 - (ν.length : Int) - 2 * (ν.headD 0 : Int)) / 2)).sum` using `Int.ediv` by `2` (exact Euclidean floor division by `2`).
- **`oneOddSize (ν : List Nat) : Bool`**: `true` iff the odd parts of `ν` are nonempty and all equal.
- **`Ccount (c : Nat) : Nat`**: `((allParts c).filter oneOddSize).length`, the count `C(c)` of partitions of `c` whose odd parts have a single distinct size (matching OEIS A090868 for `c ≥ 1`, with `Ccount 0 = 0`).
- **`Ccol (c : Nat) : Nat`**: Sum over even `0 ≤ a < c` and `a + 1 ≤ u ≤ c` of `(count of partitions of u into odd parts ≥ a + 1) * (count of partitions of c - u into even parts ≤ a)`.
- **`Rrow (ε c : Nat) : Nat`**: Sum over `2 ≤ j ≤ c + 1` and `0 ≤ m ≤ c + 1 - j` of `(count of partitions of m into odd parts < j) * (count of partitions e of c + 1 - j - m into even parts x with j ≤ x + 1 and (e.length + ε + j) % 2 = 0)`.
- **`tauL (j : Nat) : Nat`**: `((List.range' 1 j).filter (fun d => j % d == 0)).length`, divisor count `τ(j)` (with `tauL 0 = 0`).
- **`sigmaL (j : Nat) : Nat`**: `((List.range' 1 j).filter (fun d => j % d == 0)).sum`, divisor sum `σ(j)` (with `sigmaL 0 = 0`).
- **`cornerRest (l : List Nat) : Nat`**: `((l.drop 1).map (fun a => a - 1)).sum`, `∑_{r ≥ 2} (λ_r - 1)`.
- **`rowRest (l : List Nat) (j : Nat) : Nat`**: `(j - 1) + ((l.drop 1).map (fun a => a - if j ≤ a then 1 else 0)).sum`.
- **`colRest (l : List Nat) (i : Nat) : Nat`**: `(l.take (i - 1)).sum + ((l.drop i).map (fun a => a - 1)).sum`.
- **`tauSigmaExcess (J : Nat) : Nat`**: `((List.range' 1 J).map (fun j => 8 * tauL j - sigmaL j)).sum`, intentionally using truncating `Nat` subtraction to compute `∑_{j=1}^{J} max(8 τ(j) - σ(j), 0)`.
- **`tauConv (s : Nat) : Nat`**: `((List.range' 1 s).map (fun j => tauL j * pcount (s - j))).sum`.
- **`sigmaConv (s : Nat) : Nat`**: `((List.range' 1 s).map (fun j => sigmaL j * pcount (s - j))).sum`.

### 1.3. Near-Band Endpoint Predicate, Odd-Part Partition Windows, & Backward Differences (6 declarations)

- **`CompDEndpointAt (c : Nat) : Prop`**: For `c ≤ 19`, `b 20 (20 + c) < b 21 (20 + c)` if `c` is odd, `b (c + 1) (c + c) ≤ b c (c + c)` if `c` is even and `2 ≤ c`, and `True` for `c = 0`; for `20 ≤ c ≤ 663`, `b (c + 1) (c + 1 + c) < b (c + 2) (c + 1 + c)` if `c` is odd and `b (c + 1) (c + c) ≤ b c (c + c)` if `c` is even; for `c ≥ 664`, `True`.
- **`qodd (n : Nat) : Nat`**: `(oddParts n).length`, the count `q(n)` of partitions of `n` into odd parts.
- **`Qsum (n : Nat) : Nat`**: `((List.range (n + 1)).map qodd).sum`, cumulative sum `Q_1(n) = ∑_{i=0}^{n} q(i)`.
- **`qWindow (M J : Nat) : Nat`**: `((List.range (J + 1)).map (fun j => qodd (M - j))).sum`, truncated window `∑_{j=0}^{J} q(M - j)`.
- **`bdiff (h : Nat) (a : Nat → Int) (n : Nat) : Int`**: `if h ≤ n then a n - a (n - h) else a n`, backward step-`h` difference `Δ_h a` with zero extension below `0`.
- **`bdiffIter (h : Nat) : Nat → (Nat → Int) → Nat → Int`**: Iterated `t`-fold backward difference `Δ_h^t a` (`0 ↦ a`, `t + 1 ↦ bdiff h (bdiffIter h t a)`).

### 1.4. Power-Series Recurrences, Endpoint Checker, & Finite `q`-Pochhammer (18 declarations)

- **`conv (f g : Nat → Int) (n : Nat) : Int`**: `((List.range (n + 1)).map (fun i => f i * g (n - i))).sum`, Cauchy product `[x^n] f(x) g(x)`.
- **`divX (a : Nat) (f : Nat → Int) (n : Nat) : Int`**: `((List.range (n / a + 1)).map (fun j => f (n - j * a))).sum`, coefficient `[x^n] f(x)/(1 - x^a)` for `a ≥ 1`.
- **`divXNeg (a : Nat) (f : Nat → Int) (n : Nat) : Int`**: `((List.range (n / a + 1)).map (fun j => if j % 2 = 0 then f (n - j * a) else -f (n - j * a))).sum`, coefficient `[x^n] f(x)/(1 + x^a)` for `a ≥ 1`.
- **`unitSer (n : Nat) : Int`**: `if n = 0 then 1 else 0`, the constant power series `1`.
- **`pArr : Nat → Nat → Int`**: `pArr 0 = unitSer`, `pArr (m + 1) = divX (m + 1) (pArr m)`, coefficient of `∏_{a=1}^{m} (1 - x^a)^{-1}`.
- **`altArr : Nat → Nat → Int`**: `altArr 0 = unitSer`, `altArr (m + 1) = divXNeg (m + 1) (altArr m)`, coefficient of `∏_{a=1}^{m} (1 + x^a)^{-1}`.
- **`oArr (s : Nat) : Int`**: `(pArr s s - altArr s s) / 2` (exact `Int.ediv` by `2`).
- **`lArr (s : Nat) : Int`**: `((List.range' 1 s).map (fun j => (tauL j : Int) * pArr s (s - j))).sum`.
- **`doddL (N : Nat) : Nat`**: `((List.range' 1 N).filter (fun d => d % 2 == 1 && N % d == 0)).length`, count of odd divisors `d_odd(N)`.
- **`cArr (c : Nat) : Int`**: `((List.range ((c + 1) / 2)).map (fun s => pArr s s * (doddL (c - 2 * s) : Int))).sum`.
- **`wArr : Nat → Nat → Int`**: `wArr 0 = unitSer`, `wArr (u + 1) = divX (2 * u + 1) (wArr u)`, coefficient of `∏_{r=1}^{u} (1 - x^{2r - 1})^{-1}`.
- **`invArr : Nat → Nat → Int`**: `invArr 0 = unitSer`, `invArr (l + 1) = divX (2 * (l + 1)) (invArr l)`, coefficient of `1/(x^2; x^2)_l`.
- **`sArr (u e n : Nat) : Int`**: Sum over `0 ≤ l ≤ n` of `if l % 2 = e ∧ 2 * u * l ≤ n then invArr l (n - 2 * u * l) else 0`.
- **`rArr (ε c : Nat) : Int`**: Sum over `1 ≤ u ≤ c` of `(if 2 * u - 1 ≤ c then conv (wArr u) (sArr u ε) (c - (2 * u - 1)) else 0) + (if 2 * u ≤ c then conv (wArr u) (sArr u (1 - ε)) (c - 2 * u) else 0)`.
- **`img01 (H c : Nat) : Int`**: `cArr c + rArr (H % 2) c` plus, when `c % 2 = 0`, `((H : Int) * pArr (c / 2) (c / 2) - 3 * lArr (c / 2) + oArr (c / 2)) / 2` if `H % 2 = 0` or `(((H : Int) + 1) * pArr (c / 2) (c / 2) - 3 * lArr (c / 2) - oArr (c / 2)) / 2` if `H % 2 = 1`.
- **`endpointCheck (c : Nat) : Bool`**: Executable `Bool` counterpart of `CompDEndpointAt c` evaluating `img01` at `c ≤ 19` and `20 ≤ c ≤ 663` (and `true` for `c = 0` or `c ≥ 664`).
- **`mulOneMinus (a : Nat) (f : Nat → Int) (n : Nat) : Int`**: `f n - if a ≤ n then f (n - a) else 0`, multiplication by `1 - x^a`.
- **`qpoch (a : Nat) : Nat → Nat → Int`**: `qpoch a 0 = unitSer`, `qpoch a (d + 1) = mulOneMinus (a + d) (qpoch a d)`, the finite `q`-Pochhammer product `(x^a; x)_d = ∏_{i < d} (1 - x^{a + i})`.

### 1.5. Marked-Row Ratio, Majorant Convolution, & Even-Grid Collapse (10 declarations)

- **`boxGen (h d n : Nat) : List (List Nat)`**: Weakly decreasing lists of length `h` with entries in `{0, ..., d}` summing to `n`.
- **`boxCount (h d n : Nat) : Int`**: `((boxGen h d n).length : Int)`, coefficient `[x^n]` of the Gaussian binomial `[h + d choose d]_x`.
- **`ratioNum (H A r n : Nat) : Int`**: With `d = A / 2`, `h = H - 1 - A`, `E = h + 1 + r`, and `m0 = if A % 2 = 0 then 1 else 3`, returns `(-1)^r * conv (boxCount h d) (boxCount r (d - r)) ((n - shift) / 2)` when `shift := 2*d + r*(r - 1) + m0*E ≤ n` and `(n - shift) % 2 = 0`, else `0`.
- **`ratio (H n : Nat) : Int`**: Sum over `0 ≤ A < H` and `0 ≤ r ≤ A / 2` of `divX (2 * (H - 1 - A + 1 + r)) (ratioNum H A r) n`.
- **`tFive : Nat → Int`**: `wArr 5`, coefficient of `T(x) = ∏_{s ∈ {1, 3, 5, 7, 9}} (1 - x^s)^{-1}`.
- **`qBig (n : Nat) : Nat`**: Number of partitions of `n` into odd parts `≥ 11`.
- **`Vmaj (k C n : Nat) : Int`**: `(if n = 0 then (C : Int) else 0) - 1 - 2 * (k : Int) * ((k : Int) + 1) * (ratio k n - ratio (k + 1) n)`.
- **`Gmaj (k C n : Nat) : Int`**: `conv tFive (Vmaj k C) n`.
- **`gridArm (l d n : Nat) : Int`**: Sum over `0 ≤ v ≤ n` of `if d + (v + 1) * (l + 1) ≤ n then conv (boxCount l d) (qpoch (v + 1) d) (n - d - (v + 1) * (l + 1)) else 0`.
- **`gridRef (l d n : Nat) : Int`**: `if 1 ≤ n ∧ n % (l + d + 1) = 0 then 1 else 0`, coefficient `[Q^n] Q^{l+d+1}/(1 - Q^{l+d+1})`.

### 1.6. Binomials, Laurent Expressions, & Ordered-Field Crossing Algebra (9 declarations)

- **`binom : Nat → Nat → Nat`**: Pascal recurrence binomial coefficient `C(n, k)`.
- **`laurentA (H : Nat) : Rat`**: `((List.range H).map (fun A => 1 / (2 * ((H - (A + 1) / 2 : Nat) : Rat)))).sum`.
- **`laurentE (H : Nat) : Rat`**: `-((H : Rat) + laurentA H) / 2`.
- **`laurentF (H : Nat) : Rat`**: `1 + ((H * H - H * H / 4 : Nat) : Rat) / 6 - laurentA H / 12`.
- **`eqDa {α : Type} [Lean.Grind.Field α] (s k : α) : α`**: `s / (2 * (k * (k + 1)))`.
- **`eqDe {α : Type} [Lean.Grind.Field α] (s k : α) : α`**: `1 / 2 - eqDa s k / 2`.
- **`eqDf {α : Type} [Lean.Grind.Field α] (s k : α) : α`**: `-k / 4 - (3 + s) / 24 - eqDa s k / 12`.
- **`Fk {α : Type} [Lean.Grind.Field α] (k c y : α) : α`**: `1 - y - (k / 2 + 1 / 6) / (k * (k + 1) * y) - c / (k * (k + 1))`.
- **`y2 {α : Type} [Lean.Grind.Field α] (k c : α) : α`**: `1 - 1 / (2 * k) + (1 / 12 - c) / (k * k)`.

### 1.7. Periodic-Residue Tail Certificate Machinery (18 declarations)

- **`Gser (u k C n : Nat) : Int`**: `conv (wArr u) (Vmaj k C) n`.
- **`tailGeo (s h n : Nat) : Int`**: `if n < h ∧ n % s = 0 then 1 else 0`, coefficient of `(1 - x^h)/(1 - x^s)` when `s ∣ h`.
- **`tailPoly (u h : Nat) : Nat → Int`**: Fold of `conv (tailGeo (2 * t + 1) h)` over `t = 0 .. u - 1` starting from `unitSer`.
- **`tailDenoms (k : Nat) : List Nat`**: `1 :: (List.range (k + 1)).map (fun t => 2 * (t + 1))`, i.e., `[1, 2, 4, ..., 2(k + 1)]`.
- **`tailNumAt (H s n : Nat) : Int`**: Sum over `0 ≤ A < H` and `0 ≤ r ≤ A / 2` of `if 2 * (H - 1 - A + 1 + r) = s then ratioNum H A r n else 0`.
- **`tailNum (k s n : Nat) : Int`**: `(if s = 1 then -unitSer n else 0) - 2 * (k : Int) * ((k : Int) + 1) * (tailNumAt k s n - tailNumAt (k + 1) s n)`.
- **`tailTermDeg (H A r : Nat) : Nat`**: `2 * (A / 2) + r * (r - 1) + (if A % 2 = 0 then 1 else 3) * (H - 1 - A + 1 + r) + 2 * ((H - 1 - A) * (A / 2) + r * (A / 2 - r))`.
- **`tailNumDeg (k : Nat) : Nat`**: Maximum of `tailTermDeg (k + e) A r` over `e ∈ {0, 1}`, `0 ≤ A < k + e`, and `0 ≤ r ≤ A / 2`.
- **`tailComp (u h k s : Nat) : Nat → Int`**: `divX h (divX s (conv (tailPoly u h) (tailNum k s)))`.
- **`tailCompSum (u h k n : Nat) : Int`**: `((tailDenoms k).map (fun s => tailComp u h k s n)).sum`.
- **`tailPer (h s : Nat) : Nat`**: `s / Nat.gcd s h`, residual period `p_s = s / gcd(s, h)`.
- **`tailScale (h k : Nat) : Nat`**: `(tailDenoms k).foldr (fun s acc => Nat.lcm (tailPer h s) acc) 1`, common scale `P_h = lcm_{s ∈ tailDenoms k} p_s`.
- **`tailDelta (u h k B s i : Nat) : Int`**: `tailComp u h k s (B + i + h * tailPer h s) - tailComp u h k s (B + i)`.
- **`tailSlope (u h k B i : Nat) : Int`**: `((tailDenoms k).map (fun s => ((tailScale h k / tailPer h s : Nat) : Int) * tailDelta u h k B s i)).sum`.
- **`tailPhi (u h k B s i j : Nat) : Int`**: `(tailScale h k : Int) * tailComp u h k s (B + i + h * j) - (j : Int) * ((tailScale h k / tailPer h s : Nat) : Int) * tailDelta u h k B s i`.
- **`tailPhiSum (u h k B i j : Nat) : Int`**: `((tailDenoms k).map (fun s => tailPhi u h k B s i (j % tailPer h s))).sum`.
- **`minUpTo (f : Nat → Int) (p : Nat) : Int`**: `((List.range p).map f).foldl min (f 0)`.
- **`tailMin (u h k C B i : Nat) : Int`**: `(tailScale h k : Int) * (C : Int) * divX h (tailPoly u h) (B + i) + ((tailDenoms k).map (fun s => minUpTo (tailPhi u h k B s i) (tailPer h s))).sum`.

### 1.8. Real Crossing Coordinate & Real Model Function (2 noncomputable declarations)

- **`crossingY (k n : Nat) : ℝ`**: `Real.sqrt (12 * (n : ℝ) / Real.pi ^ 2) / ((k : ℝ) * ((k : ℝ) + 1))`.
- **`FkReal (k : Nat) (y : ℝ) : ℝ`**: `1 - y - ((k : ℝ) / 2 + 1 / 6) / ((k : ℝ) * ((k : ℝ) + 1) * y) - 3 / (Real.pi ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)))`.

---

## 2. Compared Pure-Kernel Lean 4 Claims (`C01`–`C83`, exact `Challenge.lean` order)

### Group A: Refutation of Conjecture 1.7, Exact Failure Bands, & Outside-Cell Lemma (`C01`–`C13`)

- **`C01` (`Spec.witness`, main):** `b 10 13 = 5` and `b 11 13 = 6`.
- **`C02` (`Spec.line`, main):** For every natural number `k` with `3 ≤ k`, `b k (k + 3) = 5` and `b (k + 1) (k + 3) = (k + 3) / 2` (natural-number floor division `⌊(k + 3)/2⌋`).
- **`C03` (`Spec.fails_at_line`, main):** For every natural number `k` with `k % 2 = 0` and `10 ≤ k`, `b k (k + 3) < b (k + 1) (k + 3)`.
- **`C04` (`Spec.conjecture17_false`, main):** `¬ Conjecture17`, i.e., Qu-Zang Conjecture 1.7 is false.
- **`C05` (`Spec.least_failure`, main):** For all natural numbers `k` and `n`, if `k % 2 = 0`, `8 ≤ k`, `n ≠ k + 1`, and `b k n < b (k + 1) n`, then `13 ≤ n`.
- **`C06` (`Spec.k_eight`, main):** For every natural number `n` with `n ≠ 9`, `b 9 n ≤ b 8 n`.
- **`C07` (`Spec.bands`, main):** For all natural numbers `k` and `n` with `k % 2 = 0`, `8 ≤ k`, `k ≤ 60`, and `n ≠ k + 1`, `b k n < b (k + 1) n` holds if and only if `k + 3 ≤ n`, `(n - k) % 2 = 1`, and `n - k ≤ cmax k`.
- **`C08` (`Spec.outside_corner`, compound_core):** For every `n : Nat` and `l : List Nat` with `l ∈ oddParts n` and `(1, 1) ∈ cells l`, `n - hook l 1 1 = cornerRest l` and `(n - hook l 1 1) % 2 = 0`.
- **`C09` (`Spec.outside_first_row`, compound_core):** For every `n : Nat`, `l : List Nat`, and `j : Nat` with `l ∈ oddParts n`, `(1, j) ∈ cells l`, and `2 ≤ j`, `n - hook l 1 j = rowRest l j` and every `a ∈ l.drop 1` satisfies `1 ≤ a - (if j ≤ a then 1 else 0)`.
- **`C10` (`Spec.outside_first_col`, compound_core):** For every `n : Nat`, `l : List Nat`, and `i : Nat` with `l ∈ oddParts n`, `(i, 1) ∈ cells l`, and `2 ≤ i`, `n - hook l i 1 = colRest l i`.
- **`C11` (`Spec.outside_interior`, compound_core):** For every `n : Nat`, `l : List Nat`, and `i, j : Nat` with `l ∈ oddParts n`, `(i, j) ∈ cells l`, `2 ≤ i`, and `2 ≤ j`, `l.getD (i - 1) 0 + (conj l j - i + 1) * (j - 1) ≤ n - hook l i j`, `hook l i j + 2 ≤ n - hook l i j`, and `4 ≤ n - hook l i j`.
- **`C12` (`Spec.fails_at_line_iff`, main):** For every natural number `k` with `3 ≤ k`, `b k (k + 3) < b (k + 1) (k + 3)` holds if and only if `9 ≤ k`.
- **`C13` (`Spec.least_failure_unique`, main):** For every natural number `k` with `k % 2 = 0`, `8 ≤ k`, `13 ≠ k + 1`, and `b k 13 < b (k + 1) 13`, we have `k = 10`.

### Group B: Divisor Cutoff, Partition Identities, & Fixed-Complement Decomposition `thm:compB` (`C14`–`C28`)

- **`C14` (`Spec.tau_sigma_tail`, supporting):** For every natural number `j` with `64 ≤ j`, `8 * tauL j ≤ sigmaL j`.
- **`C15` (`Spec.tau_sigma_head`, supporting):** `tauSigmaExcess 63 = 199`.
- **`C16` (`Spec.pcount_mono`, supporting):** For all natural numbers `s` and `t` with `s ≤ t`, `pcount s ≤ pcount t`.
- **`C17` (`Spec.Tcount_eq_sum_tau`, supporting):** For every natural number `s`, `Tcount s = tauConv s`.
- **`C18` (`Spec.mul_pcount_eq_sum_sigma`, supporting):** For every natural number `s`, `s * pcount s = sigmaConv s`.
- **`C19` (`Spec.eight_T_le`, supporting):** For every natural number `s`, `8 * Tcount s ≤ (s + 199) * pcount s`.
- **`C20` (`Spec.five_T_lt`, compound_core):** For every natural number `s` with `332 ≤ s`, `5 * Tcount s < s * pcount s`.
- **`C21` (`Spec.Ccount_odd_le`, supporting):** For every natural number `s`, `Ccount (2 * s + 1) ≤ pcount s + 2 * Tcount s`.
- **`C22` (`Spec.Plin_even`, supporting):** For all natural numbers `H` and `c` with `H % 2 = 0`, `Plin H c = (pcount (c / 2) : Int) * ((H / 2 : Nat) : Int) - (Tcount (c / 2) : Int) - (Fcount (c / 2) : Int)`.
- **`C23` (`Spec.Plin_odd`, supporting):** For all natural numbers `H` and `c` with `H % 2 = 1`, `Plin H c = (pcount (c / 2) : Int) * (((H + 1) / 2 : Nat) : Int) - 2 * (Tcount (c / 2) : Int) + (Fcount (c / 2) : Int)`.
- **`C24` (`Spec.Ccol_eq_Ccount`, supporting):** For every natural number `c`, `Ccol c = Ccount c`.
- **`C25` (`Spec.compB`, main):** For all natural numbers `c` and `H` with `c ≤ H` and `1 ≤ H`, `(b H (H + c) : Int) = (if c % 2 = 0 then Plin H c else 0) + (Rrow (H % 2) c : Int) + (Ccount c : Int)`.
- **`C26` (`Spec.compB_sharp`, compound_core):** For every natural number `c` with `2 ≤ c`, `(b (c - 1) (2 * c - 1) : Int) = (if c % 2 = 0 then Plin (c - 1) c else 0) + (Rrow ((c - 1) % 2) c : Int) + (Ccount c : Int) + (if c % 2 = 0 then 1 else -1)`.
- **`C27` (`Spec.compB_odd_parity`, compound_core):** For all natural numbers `c` and `H` with `c % 2 = 1` and `c ≤ H`, `b (H + 2) (H + 2 + c) = b H (H + c)`.
- **`C28` (`Spec.compB_even_affine`, compound_core):** For all natural numbers `c` and `H` with `c % 2 = 0`, `c ≤ H`, and `1 ≤ H`, `(b (H + 2) (H + 2 + c) : Int) = (b H (H + c) : Int) + (pcount (c / 2) : Int)`.

### Group C: Universal Near-Band Lemmas & Conditional Endpoint Lifting (`C29`–`C37`)

- **`C29` (`Spec.Rrow_one_le_zero`, supporting):** For every natural number `c`, `Rrow 1 c ≤ Rrow 0 (c + 1)`.
- **`C30` (`Spec.Rrow_odd_excess_le`, supporting):** For every natural number `s`, `Rrow 0 (2 * s + 1) ≤ Rrow 1 (2 * s) + pcount s + Tcount s`.
- **`C31` (`Spec.compD_odd_endpoint`, supporting):** For every natural number `s` with `332 ≤ s`, `b (2 * s + 2) (4 * s + 3) < b (2 * s + 3) (4 * s + 3)`.
- **`C32` (`Spec.compD_even_endpoint`, supporting):** For every natural number `s` with `332 ≤ s`, `b (2 * s + 1) (4 * s) ≤ b (2 * s) (4 * s)`.
- **`C33` (`Spec.compD_odd_step`, supporting):** For all natural numbers `c` and `k` with `c % 2 = 1` and `c ≤ k`, `(b (k + 2) (k + 2 + c) : Int) - (b (k + 3) (k + 2 + c) : Int) = (b k (k + c) : Int) - (b (k + 1) (k + c) : Int) - (pcount (c / 2) : Int)`.
- **`C34` (`Spec.compD_even_step`, supporting):** For all natural numbers `c` and `k` with `c % 2 = 0`, `2 ≤ c`, and `c ≤ k`, `(b (k + 2) (k + 2 + c) : Int) - (b (k + 3) (k + 2 + c) : Int) = (b k (k + c) : Int) - (b (k + 1) (k + c) : Int) + (pcount (c / 2) : Int)`.
- **`C35` (`Spec.compD_of_endpoints`, compound_core):** For all natural numbers `k` and `c` with `k % 2 = 0`, `20 ≤ k`, `1 ≤ c`, `c ≤ k`, and `CompDEndpointAt c`, `b k (k + c) < b (k + 1) (k + c)` holds if and only if `c % 2 = 1`.
- **`C36` (`Spec.compD_even_of_endpoints`, compound_core):** For all natural numbers `k` and `c` with `k % 2 = 0`, `c % 2 = 0`, `2 ≤ c`, `c ≤ k`, and `CompDEndpointAt c`, `b (k + 1) (k + c) ≤ b k (k + c)`.
- **`C37` (`Spec.compD_diag_of_endpoints`, compound_core):** For every natural number `m` with `9 ≤ m` and `CompDEndpointAt (2 * m + 1)`, `b (2 * m + 2) (4 * m + 3) < b (2 * m + 3) (4 * m + 3)`.

### Group D: Odd-`k` Negative-Set Implications & Backward-Difference Certificate Soundness (`C38`–`C42`)

- **`C38` (`Spec.qodd_pos`, supporting):** For every natural number `n`, `0 < qodd n`.
- **`C39` (`Spec.qodd_ratio_mono`, supporting):** For all natural numbers `j, m, n` with `j + 32 ≤ m`, `m ≤ n`, and `∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r`, we have `qodd (m - j) * qodd n ≤ qodd (n - j) * qodd m`.
- **`C40` (`Spec.compC_tail_neg`, compound_core):** For all natural numbers `k, C, M, J, n` with `1 ≤ k`, `J + 32 ≤ M`, `M ≤ n`, `C * qodd M < qWindow M J`, `∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r`, and `2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤ (C : Int) * (qodd n : Int) - (Qsum n : Int)`, we have `b k n < b (k + 1) n`.
- **`C41` (`Spec.compC_neg_set`, compound_core):** For all natural numbers `k, C, M, J, c0, Nstar, n` with `1 ≤ k`, `J + 32 ≤ M`, `Nstar ≤ M`, `C * qodd M < qWindow M J`, `∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r`, `M ≤ n → 2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤ (C : Int) * (qodd n : Int) - (Qsum n : Int)`, and `∀ m : Nat, m < M → (b k m < b (k + 1) m ↔ ((k + 1 ≤ m ∧ m ≤ k + c0 ∧ (m - k) % 2 = 1) ∨ Nstar ≤ m))`, we have `b k n < b (k + 1) n ↔ ((k + 1 ≤ n ∧ n ≤ k + c0 ∧ (n - k) % 2 = 1) ∨ Nstar ≤ n)`.
- **`C42` (`Spec.nonneg_of_bdiff_cert`, compound_core):** For every `a : Nat → Int` and natural numbers `h, r, B` with `1 ≤ h`, `h ≤ B`, `∀ n : Nat, B ≤ n → 0 ≤ bdiffIter h r a n`, `∀ t : Nat, 1 ≤ t → t < r → ∀ n : Nat, B - h ≤ n → n < B → 0 ≤ bdiffIter h t a n`, and `∀ n : Nat, n < B → 0 ≤ a n`, we have `∀ n : Nat, 0 ≤ a n`.

### Group E: Recurrence Correctness & Small-Complement Endpoint Verification (`C43`–`C51`)

- **`C43` (`Spec.pArr_eq`, supporting):** For all natural numbers `m` and `s` with `s ≤ m`, `pArr m s = (pcount s : Int)`.
- **`C44` (`Spec.altArr_eq`, supporting):** For every natural number `s`, `altArr s s = (pcount s : Int) - 2 * ((Tcount s : Int) - 2 * (Fcount s : Int))`.
- **`C45` (`Spec.oArr_eq`, supporting):** For every natural number `s`, `oArr s = (Tcount s : Int) - 2 * (Fcount s : Int)`.
- **`C46` (`Spec.lArr_eq`, supporting):** For every natural number `s`, `lArr s = (Tcount s : Int)`.
- **`C47` (`Spec.cArr_eq`, supporting):** For every natural number `c`, `cArr c = (Ccount c : Int)`.
- **`C48` (`Spec.rArr_eq`, supporting):** For all natural numbers `ε` and `c` with `ε ≤ 1`, `rArr ε c = (Rrow ε c : Int)`.
- **`C49` (`Spec.img01_eq`, supporting):** For all natural numbers `H` and `c` with `max c 1 ≤ H`, `img01 H c = (b H (H + c) : Int)`.
- **`C50` (`Spec.endpointCheck_iff`, supporting):** For every natural number `c`, `endpointCheck c = true` holds if and only if `CompDEndpointAt c`.
- **`C51` (`Spec.compD_endpoint_le19`, supporting):** For every natural number `c` with `c ≤ 19`, `CompDEndpointAt c`.

### Group F: Marked-Row Identity & Majorant Convolution Chain (`C52`–`C55`)

- **`C52` (`Spec.b_eq_conv_ratio`, supporting):** For all natural numbers `H` and `n` with `1 ≤ H`, `(b H n : Int) = conv (fun m => (qodd m : Int)) (ratio H) n`.
- **`C53` (`Spec.qodd_eq_conv_qBig`, supporting):** For every natural number `n`, `(qodd n : Int) = conv (fun m => (qBig m : Int)) tFive n`.
- **`C54` (`Spec.conv_qBig_Gmaj`, supporting):** For all natural numbers `k, C, n` with `1 ≤ k`, `conv (fun m => (qBig m : Int)) (Gmaj k C) n = (C : Int) * (qodd n : Int) - (Qsum n : Int) - 2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int))`.
- **`C55` (`Spec.compC_maj_of_Gmaj`, compound_core):** For all natural numbers `k, C, n` with `1 ≤ k` and `∀ m : Nat, m ≤ n → 0 ≤ Gmaj k C m`, we have `2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤ (C : Int) * (qodd n : Int) - (Qsum n : Int)`.

### Group G: Binomial Cancellations, Even-Grid Collapse, Laurent Differences, & Ordered-Field Crossing Algebra (`C56`–`C69`)

- **`C56` (`Spec.beta_sum`, supporting):** For all natural numbers `h` and `d`, `((List.range (d + 1)).map (fun r => (if r % 2 = 0 then (1 : Rat) else -1) * ((binom (h + d) d : Nat) : Rat) * ((binom d r : Nat) : Rat) / ((h + 1 + r : Nat) : Rat))).sum = 1 / ((h + d + 1 : Nat) : Rat)`.
- **`C57` (`Spec.alt_binom_pow`, supporting):** For all natural numbers `d` and `j` with `j < d`, `((List.range (d + 1)).map (fun r => (if r % 2 = 0 then (1 : Int) else -1) * (binom d r : Int) * (r : Int) ^ j)).sum = 0`.
- **`C58` (`Spec.grid_collapse`, supporting):** For all natural numbers `l, d, n`, `gridArm l d n = gridRef l d n`.
- **`C59` (`Spec.laurent_Da`, supporting):** For every natural number `k` with `1 ≤ k`, `laurentA k - laurentA (k + 1) = eqDa (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat)`.
- **`C60` (`Spec.laurent_De`, supporting):** For every natural number `k` with `1 ≤ k`, `laurentE k - laurentE (k + 1) = eqDe (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat)`.
- **`C61` (`Spec.laurent_Df`, supporting):** For every natural number `k` with `1 ≤ k`, `laurentF k - laurentF (k + 1) = eqDf (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat)`.
- **`C62` (`Spec.Fk_quadratic`, supporting):** Over any linearly ordered field `α` (`Lean.Grind.Field α`, `LE α`, `LT α`, `Std.IsLinearOrder α`, `Std.LawfulOrderLT α`, `Lean.Grind.OrderedRing α`) and `k, c, y : α` with `0 < k` and `y ≠ 0`, `k * (k + 1) * y * Fk k c y = -(k * (k + 1) * y * y - (k * (k + 1) - c) * y + (k / 2 + 1 / 6))`.
- **`C63` (`Spec.Fk_half_pos`, supporting):** Over any linearly ordered field `α` (`Lean.Grind.Field α`, `LE α`, `LT α`, `Std.IsLinearOrder α`, `Std.LawfulOrderLT α`, `Lean.Grind.OrderedRing α`) and `k, c : α` with `3 ≤ k`, `0 ≤ c`, and `c ≤ 1`, `0 < Fk k c (1 / 2)`.
- **`C64` (`Spec.Fk_slope`, supporting):** Over any linearly ordered field `α` (`Lean.Grind.Field α`, `LE α`, `LT α`, `Std.IsLinearOrder α`, `Std.LawfulOrderLT α`, `Lean.Grind.OrderedRing α`) and `k, c, y, y' : α` with `4 ≤ k`, `1 / 2 ≤ y`, and `y ≤ y'`, `(y' - y) / 2 ≤ Fk k c y - Fk k c y'`.
- **`C65` (`Spec.Fk_y2`, supporting):** Over any linearly ordered field `α` (`Lean.Grind.Field α`, `LE α`, `LT α`, `Std.IsLinearOrder α`, `Std.LawfulOrderLT α`, `Lean.Grind.OrderedRing α`) and `k, c : α` with `2 ≤ k`, `0 ≤ c`, and `c ≤ 1`, `144 * (k * k * k) * (k * (k + 1)) * y2 k c * Fk k c (y2 k c) = -((36 - 72 * c) * (k * k) + (132 * c - 11) * k + (144 * c * c - 24 * c + 1))`.
- **`C66` (`Spec.Fk_y2_small`, supporting):** Over any linearly ordered field `α` (`Lean.Grind.Field α`, `LE α`, `LT α`, `Std.IsLinearOrder α`, `Std.LawfulOrderLT α`, `Lean.Grind.OrderedRing α`) and `k, c : α` with `5 ≤ k`, `0 ≤ c`, and `c ≤ 1`, `-1 / (k * k * k) ≤ Fk k c (y2 k c)` and `Fk k c (y2 k c) ≤ 1 / (k * k * k)`.
- **`C67` (`Spec.root_near_y2`, supporting):** Over any linearly ordered field `α` (`Lean.Grind.Field α`, `LE α`, `LT α`, `Std.IsLinearOrder α`, `Std.LawfulOrderLT α`, `Lean.Grind.OrderedRing α`) and `k, c, y : α` with `5 ≤ k`, `0 ≤ c`, `c ≤ 1`, `1 / 2 ≤ y`, and `Fk k c y = 0`, `y2 k c - 2 / (k * k * k) ≤ y` and `y ≤ y2 k c + 2 / (k * k * k)`.
- **`C68` (`Spec.nstar_coeff`, supporting):** Over any linearly ordered field `α` (`Lean.Grind.Field α`, `LE α`, `LT α`, `Std.IsLinearOrder α`, `Std.LawfulOrderLT α`, `Lean.Grind.OrderedRing α`) and `k, c : α` with `0 < k`, `(k + 1) / k * (y2 k c * y2 k c) = 1 - (7 / 12 + 2 * c) / (k * k) + (1 / 3 - c) / (k * k * k) + (c * c + 5 * c / 6 - 11 / 144) / (k * k * k * k) + (c * c - c / 6 + 1 / 144) / (k * k * k * k * k)`.
- **`C69` (`Spec.crossing_main`, supporting):** Over any linearly ordered field `α` (`Lean.Grind.Field α`, `LE α`, `LT α`, `Std.IsLinearOrder α`, `Std.LawfulOrderLT α`, `Lean.Grind.OrderedRing α`) and `k, c, y : α` with `0 < k` and `y ≠ 0`, `2 * (eqDa (-1) k * (k * (k + 1) * y + 1 / 2 + c) + eqDe (-1) k + eqDf (-1) k / (k * (k + 1) * y)) = Fk k c y + 1 / (12 * (k * (k + 1)) * (k * (k + 1)) * y)`.

### Group H: Periodic-Residue Tail Decomposition & Finite-to-Universal Certificate Chain (`C70`–`C77`)

- **`C70` (`Spec.Gser_five`, supporting):** `Gser 5 = Gmaj` as functions `Nat → Nat → Nat → Int`.
- **`C71` (`Spec.tail_decomp`, supporting):** For all natural numbers `u, h, k, C, n` with `1 ≤ u`, `1 ≤ h`, and `∀ t : Nat, t < u → h % (2 * t + 1) = 0`, `bdiffIter h (u - 1) (Gser u k C) n = (C : Int) * divX h (tailPoly u h) n + tailCompSum u h k n`.
- **`C72` (`Spec.tail_residue`, supporting):** For all natural numbers `u, h, k, C, B, i, j` with `1 ≤ u`, `1 ≤ h`, `∀ t : Nat, t < u → h % (2 * t + 1) = 0`, and `u * h + tailNumDeg k ≤ B`, `(tailScale h k : Int) * bdiffIter h (u - 1) (Gser u k C) (B + i + h * j) = (tailScale h k : Int) * (C : Int) * divX h (tailPoly u h) (B + i) + tailPhiSum u h k B i j + (j : Int) * tailSlope u h k B i`.
- **`C73` (`Spec.tail_decomp_Gmaj`, supporting):** For all natural numbers `k, C, n`, `bdiffIter 315 4 (Gmaj k C) n = (C : Int) * divX 315 (tailPoly 5 315) n + tailCompSum 5 315 k n`.
- **`C74` (`Spec.tail_residue_Gmaj`, supporting):** For all natural numbers `k, C, B, i, j` with `5 * 315 + tailNumDeg k ≤ B`, `(tailScale 315 k : Int) * bdiffIter 315 4 (Gmaj k C) (B + i + 315 * j) = (tailScale 315 k : Int) * (C : Int) * divX 315 (tailPoly 5 315) (B + i) + tailPhiSum 5 315 k B i j + (j : Int) * tailSlope 5 315 k B i`.
- **`C75` (`Spec.htail_of_tail_checks`, compound_core):** For all natural numbers `u, h, k, C, B` with `1 ≤ u`, `1 ≤ h`, `∀ t : Nat, t < u → h % (2 * t + 1) = 0`, `u * h + tailNumDeg k ≤ B`, `∀ i : Nat, i < h → tailSlope u h k B i = 0`, and `∀ i : Nat, i < h → 0 ≤ tailMin u h k C B i`, we have `∀ n : Nat, B ≤ n → 0 ≤ bdiffIter h (u - 1) (Gser u k C) n`.
- **`C76` (`Spec.Gser_nonneg_of_tail_checks`, compound_core):** For all natural numbers `u, h, k, C, B` with `1 ≤ u`, `1 ≤ h`, `∀ t : Nat, t < u → h % (2 * t + 1) = 0`, `u * h + tailNumDeg k ≤ B`, `∀ i : Nat, i < h → tailSlope u h k B i = 0`, `∀ i : Nat, i < h → 0 ≤ tailMin u h k C B i`, `∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B → 0 ≤ bdiffIter h t (Gser u k C) m`, and `∀ m : Nat, m < B → 0 ≤ Gser u k C m`, we have `∀ n : Nat, 0 ≤ Gser u k C n`.
- **`C77` (`Spec.compC_maj_of_tail_checks`, compound_core):** For all natural numbers `u, h, k, C, B, n` with `1 ≤ u`, `1 ≤ h`, `∀ t : Nat, t < u → h % (2 * t + 1) = 0`, `1 ≤ k`, `u * h + tailNumDeg k ≤ B`, `∀ i : Nat, i < h → tailSlope u h k B i = 0`, `∀ i : Nat, i < h → 0 ≤ tailMin u h k C B i`, `∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B → 0 ≤ bdiffIter h t (Gser u k C) m`, and `∀ m : Nat, m < B → 0 ≤ Gser u k C m`, we have `2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤ (C : Int) * (qodd n : Int) - (Qsum n : Int)`.

### Group I: Unconditional Near-Band Parity Law `thm:compD` & Unconditional Uniform Odd-`k` Crossing Asymptotic `thm:compC-asymp` (`C78`–`C83`)

- **`C78` (`Spec.compD_endpoint`, compound_core):** For every natural number `c`, `CompDEndpointAt c` holds unconditionally in the Lean 4 kernel (discharging all `644` finite complements `20 ≤ c ≤ 663` as well as `c ≤ 19` and `c ≥ 664`).
- **`C79` (`Spec.compD`, main):** For all natural numbers `k` and `c` with `k % 2 = 0`, `20 ≤ k`, `1 ≤ c`, and `c ≤ k`, `b k (k + c) < b (k + 1) (k + c)` holds if and only if `c % 2 = 1`.
- **`C80` (`Spec.compD_even`, compound_core):** For all natural numbers `k` and `c` with `k % 2 = 0`, `c % 2 = 0`, `2 ≤ c`, and `c ≤ k`, `b (k + 1) (k + c) ≤ b k (k + c)`.
- **`C81` (`Spec.compD_diag`, compound_core):** For every natural number `m` with `9 ≤ m`, `b (2 * m + 2) (4 * m + 3) < b (2 * m + 3) (4 * m + 3)`.
- **`C82` (`Spec.FkReal_unique_root`, compound_core):** For every natural number `k` with `5 ≤ k`, there exists `y0 : ℝ` such that `1 / 2 ≤ y0`, `y0 ≤ 1`, `FkReal k y0 = 0`, and every `y : ℝ` with `1 / 2 ≤ y` and `FkReal k y = 0` satisfies `y = y0`.
- **`C83` (`Spec.compC_asymp`, main):** There exist `k0 : Nat` and `C_W, C_N : ℝ` with `5 ≤ k0`, `0 < C_W`, and `0 < C_N` such that for every `k : Nat` with `k % 2 = 1` and `k0 ≤ k`, there exists `y0 : ℝ` with `1 / 2 ≤ y0`, `y0 ≤ 1`, `FkReal k y0 = 0`, and uniqueness `∀ y : ℝ, 1 / 2 ≤ y → FkReal k y = 0 → y = y0`; for every `n : Nat`, `1 / 2 ≤ crossingY k n` and `crossingY k n < y0 - C_W / (k : ℝ) ^ 3` imply `b (k + 1) n < b k n`, and `y0 + C_W / (k : ℝ) ^ 3 < crossingY k n` implies `b k n < b (k + 1) n`; and there exists `Nstar : Nat` with `1 ≤ Nstar`, `b (k + 1) (Nstar - 1) ≤ b k (Nstar - 1)`, `∀ n : Nat, Nstar ≤ n → b k n < b (k + 1) n`, `crossingY k (Nstar - 1) ≤ y0 + C_W / (k : ℝ) ^ 3`, `y0 - C_W / (k : ℝ) ^ 3 ≤ crossingY k Nstar`, and `|(Nstar : ℝ) / ((Real.pi ^ 2 / 12) * (k : ℝ) ^ 3 * ((k : ℝ) + 1)) - (1 - (7 / 12 + 6 / Real.pi ^ 2) / (k : ℝ) ^ 2)| ≤ C_N / (k : ℝ) ^ 3`.

---

## 3. Outside-Lean Barrier (`U01`, Remaining Irreducible External Boundary in `BARRIERS.md`)

- **`U01` (`thm:compC-finite`, `outside_lean_class: external_literature_not_in_mathlib`, `is_main: false`, `role: outside_lean_barrier`):** For each fixed odd `k ∈ {3, 5, 7, 9, 11, 13}`, the negative set `{n ≥ 0 : b(k, n) < b(k + 1, n)}` equals the union of the finite odd-complement band `{k + c : c odd, 1 ≤ c ≤ c^0(k)}` and the infinite tail `{n ≥ N^*(k)}` where `(N^*(3), N^*(5), N^*(7), N^*(9), N^*(11), N^*(13)) = (82, 587, 2202, 5908, 13009, 25122)`.
  - **What IS kernel-proved in Lean 4:** All `17` structural, generating-function, and periodic-residue deductions behind `thm:compC-finite` (`C38`–`C42`, `C52`–`C55`, `C70`–`C77`).
  - **Irreducible external barriers:** (1) **External literature not in Mathlib (`external_literature_not_in_mathlib`):** Dong and Ji (*Higher order Turan inequalities for the distinct partition function*, J. Number Theory 260 (2024), Section 5, `doi:10.1016/j.jnt.2024.01.002`, `arXiv:2303.05243`) proving log-concavity `q(r - 1) * q(r + 1) ≤ q(r)^2` for all `r ≥ 33` via Hua's Rademacher-Bessel series (not in Mathlib). (2) **Pure-kernel computation scale (`external_compute_scale`):** Exact ~415-bit integer evaluations of the prefix `0 ≤ n < M = 30,000` (~`4.5 × 10^6` multi-precision integer additions), the `M = 30,000` ratio floor, and the step-`315` periodic-residue certificate checks (`tailSlope = 0`, `tailMin ≥ 0`, boundary blocks, and prefix `0 ≤ m < B` with `B ∈ {1890, 2205}` and `tailScale 315 13 = 2288`), independently replayed in exact GMP/Python arithmetic (`evidence/falsifier-record/verify_thm31_certs.c`, `evidence/replay/tail_checks_lean_defs.py`).

---

## 4. Statement-Precision & Prior-Work Notes

1. **`laurentE` and `laurentF` domain vs Laurent identification:** `Spec.laurent_De` (`C60`) and `Spec.laurent_Df` (`C61`) prove exact algebraic difference identities for `laurentE` and `laurentF` at all `k ≥ 1`; in the companion paper, `laurentE H` and `laurentF H` match the constant and linear Laurent coefficients of `R_H` at `q = 1` for `H ≥ 3` (not `H = 1`).
2. **Order note between `Challenge.lean` and `comparator.json`:** `Challenge.lean` declares `tail_decomp_Gmaj`, `tail_residue_Gmaj` (`C73`–`C74`) before `htail_of_tail_checks`, `Gser_nonneg_of_tail_checks`, `compC_maj_of_tail_checks` (`C75`–`C77`), whereas `comparator.json` and `Verify.lean` list the exact same `83` theorems with those two adjacent blocks swapped. Both files cover the identical set of `83` compared theorems.
3. **`qodd_pos` (`C38`) non-vacuity witness:** `Spec.qodd_pos` has a single unconstrained `Nat` binder (`∀ n : Nat, 0 < qodd n`), matching the kernel-bound witness `OddPartHooksQuZangConjectureFails.Sanity.Rrow_one_le_zero_nonvacuous : ∃ (_c : Nat), True` in `Sanity.lean` (alongside `13` other `∃ (_ : Nat), True` witnesses). The other `77` kernel binder-bearing compared theorems carry their exact eponymous witness `OddPartHooksQuZangConjectureFails.Sanity.<short>_nonvacuous`, and the `5` kernel binder-free theorems (`C01 witness`, `C04 conjecture17_false`, `C15 tau_sigma_head`, `C70 Gser_five`, `C83 compC_asymp`) require no non-vacuity witness (`""`).
4. **Open problems not claimed:** The exact band end `c_max(k)` for arbitrary even `k > 60` (and its saddle-point heuristic `c_max(k) ~ π^2 k^2 / (27 (log k)^2)`) and explicit negative sets for odd `15 ≤ k < k_0` remain open.
5. **Prior-work boundaries (logged in `evidence/prior-work/searchlog.md`):** Craig-Dawsey-Han (`arXiv:2311.15013`), Singh-Barman (`arXiv:2404.07485v2`), Qu-Zang (`arXiv:2501.13753v1`), Kim (`arXiv:2501.10916v2`), Dong-Ji (`arXiv:2303.05243`), Erdos (1942), Knopfmacher-Robbins (2005), OEIS A090868, and paywalled He-Liu (J. Number Theory 278 (2026) 353-379, full text unread, publisher abstract checked confirming non-strict `b(4, n) ≥ b(3, n)` for `n ≥ 82`).
