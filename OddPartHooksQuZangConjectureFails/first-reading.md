# Blind first reading: `OddPartHooksQuZangConjectureFails.Spec` (module `Challenge`)

This reading uses only `fidelity-packet.json`. No paper, ledger, README, doc comments or proof files were read. Per-item readings are in `backtranslation.json`.

## 1. Packet identity

- Canonical JSON SHA-256 (sorted keys, compact separators, UTF-8): `16a198ed7f4881217d2e637ac1db1205a54d9da53502e8ded578374fb229405e`. This matches the brief.
- Raw file SHA-256: `99aca1e3a1d451e5a5039f98bff681dd1ba3818ad1cf638bbbffa99e54014d0a`. This matches the brief.
- Counts: **90** definitions, **83** theorems and **133** kernel footguns (41 `division_operator`, 1 `junk_value_api`, 47 `modulo_operator`, 44 `nat_truncating_sub`).
- `backtranslation.json` covers all 90 definitions and all 83 theorems by exact name. A Python self-check confirmed this.

## 2. Definitions (90), grouped

**Core objects: partitions, hooks, `Conjecture17`, `cmax`.**
- `gen f n x` enumerates partitions of `n` into odd parts, each at most `x`, as weakly decreasing lists. `f` is fuel. `oddParts n = gen n n n`.
- `partsGen` and `allParts` do the same for unrestricted parts.
- `cells l` lists the pairs `(i,j)` with `1 ≤ i ≤ len l` and `1 ≤ j ≤ l_i`.
- `conj l j = #{a ∈ l : j ≤ a}`.
- `hook l i j = (l_i − j) + (conj l j − i) + 1`. All of its subtractions truncate in Nat, but they are exact on cells of a sorted list.
- `hooks l` is the list of hook lengths of `l`. `b k n` is the total number of hooks of length `k` over all odd-part partitions of `n`.
- `Conjecture17` says: for all `k, n`, if `k` is even, `8 ≤ k` and `n ≠ k+1`, then `b (k+1) n ≤ b k n`.
- `cmax` is a lookup table with 27 explicit entries, one for each even k from 8 to 60: 8→0, 10→5, 12→7, 14→9, 16→13, 18→15, 20→19, 22→21, 24→25, 26→29, 28→33, 30→39, 32→43, 34→47, 36→53, 38→57, 40→63, 42→69, 44→75, 46→81, 48→87, 50→93, 52→99, 54→107, 56→113, 58→121, 60→129. Every other input gives 0.

**Unrestricted partitions, divisors and complement terms.**
- Counting functions:
  - `pcount = p(s)`
  - `Tcount` is the total number of parts
  - `Fcount = Σ ⌊len/2⌋`
  - `tauL = τ`, `sigmaL = σ`, `doddL` is the number of odd divisors (all three give 0 at 0)
  - `tauConv` and `sigmaConv` are convolutions with `p`
- `tauSigmaExcess J = Σ_{j=1}^{J} max(8τ(j) − σ(j), 0)`, where the positive part comes from Nat truncation.
- `oneOddSize`: the partition has at least one odd part, and all its odd parts are equal. `Ccount` counts such partitions.
- `Ccol` is a double sum of products of counts: odd parts `≥ a+1` times even parts `≤ a`.
- `Rrow ε c` is a double sum: odd parts `< j` times even parts `≥ j−1`, with a parity constraint on `len e + ε + j`.
- `Plin H c = Σ_{ν ⊢ ⌊c/2⌋} ⌊(H + 1 − len ν − 2·max ν)/2⌋`. The division is Int division (Euclidean, so floor for divisor 2), and the numerator can be negative.

**`CompDEndpointAt`, `qodd`, `bdiffIter`.**
- `CompDEndpointAt c` is defined piecewise:
  - for `c ≤ 19`: if c is odd, `b 20 (20+c) < b 21 (20+c)`; if c is even and `c ≥ 2`, `b (c+1)(2c) ≤ b c (2c)`; at `c = 0`, True
  - for `20 ≤ c ≤ 663`: if c is odd, `b (c+1)(2c+1) < b (c+2)(2c+1)`; if c is even, `b (c+1)(2c) ≤ b c (2c)`
  - for `c ≥ 664`: True
- `qodd n = #oddParts n`, `Qsum n = Σ_{m≤n} qodd m`, `qWindow M J = Σ_{j≤J} qodd (M−j)`. In `qWindow`, `M − j` truncates.
- `qBig` counts partitions into odd parts `≥ 11`.
- `bdiff h a n` gives the coefficients of `(1−x^h)A`, with `n − h` guarded. `bdiffIter h t` applies it `t` times.

**Power series as `ℕ → ℤ` coefficient functions; `img01`, `endpointCheck`, `qpoch`.**
- `unitSer` is the series 1. `conv` is the Cauchy product.
- `divX a` multiplies by `1/(1−x^a)` and `divXNeg a` by `1/(1+x^a)`. Edge case: `n/0 = 0`, so `divX 0` and `divXNeg 0` are the identity.
- The product series, read from their recursions:
  - `pArr m = ∏_{i≤m} 1/(1−x^i)`
  - `invArr m = ∏_{i≤m} 1/(1−x^{2i})`
  - `altArr m = ∏_{i≤m} 1/(1+x^i)`
  - `wArr m = ∏_{t<m} 1/(1−x^{2t+1})`
  - `tFive = wArr 5`
- `mulOneMinus a` multiplies by `(1−x^a)`. `qpoch a m = ∏_{i<m}(1−x^{a+i})`; with `a = 0` and `m ≥ 1` it is the zero series.
- `cArr`, `lArr`, `oArr = (pArr s s − altArr s s)/2` (Int division), `sArr`, `rArr` and `img01` build `b H (H+c)` piece by piece.
- In `rArr`, `1 − ε` truncates to 0 for `ε ≥ 1`.
- `endpointCheck` is the Boolean mirror of `CompDEndpointAt`, built from `img01`. Its `c − 1` is only evaluated when `c ≥ 1`.

**`boxCount`, `ratio`, `Vmaj`, `Gmaj`, `gridArm`.**
- `boxGen h x n` lists weakly decreasing length-`h` lists with entries in `[0, x]` that sum to `n`. `boxCount` counts them, which gives the Gaussian binomial `[h+d choose h]`.
- `ratioNum H A r n` uses the shift `D = 2⌊A/2⌋ + r(r−1) + (1 or 3)·((H−1−A)+1+r)`. When `D ≤ n` and `n − D` is even, it equals `(−1)^r · conv(boxCount(H−1−A, ⌊A/2⌋), boxCount(r, ⌊A/2⌋−r))((n−D)/2)`; otherwise it is 0.
- `ratio H n = Σ_{A<H} Σ_{r≤⌊A/2⌋} divX(2(H−A+r))(ratioNum H A r) n`.
- `Vmaj k C n = [n=0]C − 1 − 2k(k+1)(ratio k n − ratio (k+1) n)`. The `−1` applies at every `n`.
- `Gmaj = conv tFive Vmaj` and `Gser u = conv (wArr u) Vmaj`.
- `gridArm` is a guarded sum of `conv(boxCount l d, qpoch (v+1) d)`. `gridRef l d n = [n ≥ 1 ∧ (l+d+1) ∣ n]`.

**`binom`, `laurent*`, `eqD*`, `Fk`, `y2`.**
- `binom` is Pascal's rule; it gives 0 for `k > n`.
- `laurentA H = Σ_{A<H} 1/(2(H − ⌊(A+1)/2⌋))` over ℚ. The denominator is at least 2.
- `laurentE H = −(H + laurentA H)/2`.
- `laurentF H = 1 + (H² − ⌊H²/4⌋)/6 − laurentA H/12`.
- The following live in a generic `Lean.Grind.Field`, where `x/0 = 0`:
  - `eqDa s k = s/(2k(k+1))`
  - `eqDe = 1/2 − eqDa/2`
  - `eqDf = −k/4 − (3+s)/24 − eqDa/12`
  - `Fk k c y = 1 − y − (k/2 + 1/6)/(k(k+1)y) − c/(k(k+1))`
  - `y2 k c = 1 − 1/(2k) + (1/12 − c)/k²`

**`Gser`, the `tail*` family, `minUpTo`.**
- `tailDenoms k = [1, 2, 4, …, 2(k+1)]`.
- `tailNumAt` collects the `ratioNum` terms whose denominator equals `s`. `tailNum` combines them like `Vmaj`.
- `tailGeo s h = Σ_{0≤ms<h} x^{ms}`. `tailPoly u h = ∏_{t<u} tailGeo(2t+1, h)`.
- `tailComp = divX h (divX s (tailPoly · tailNum))`. `tailCompSum` sums it over `s`.
- `tailPer h s = s / gcd(s,h)`; `tailScale` is the lcm of the `tailPer` values.
- `tailDelta`, `tailPhi`, `tailPhiSum`, `tailSlope` and `tailMin` handle the periodic residue bookkeeping. They use Nat division `tailScale/tailPer`, which is exact, and `j % tailPer`.
- `tailTermDeg` is a degree bound and `tailNumDeg k` is its maximum (a foldr max with base 0).
- `minUpTo f p = min_{j<p} f j`, with `minUpTo f 0 = f 0`.

**`crossingY`, `FkReal`.**
- `crossingY k n = √(12n/π²)/(k(k+1))`. The radicand is never negative because `n` is a Nat. At `k = 0` the value is 0.
- `FkReal k y` is `Fk` at `c = 3/π²` over ℝ, so `FkReal 0 y = 1 − y`.

## 3. Theorems (83), grouped, with the formal details flagged

**Refutation and band structure.**
- `witness`: `b 10 13 = 5 ∧ b 11 13 = 6`.
- `conjecture17_false : ¬Conjecture17`.
- `least_failure`: every failure (k even, `≥ 8`, `n ≠ k+1`) has `n ≥ 13`.
- `least_failure_unique`: at `n = 13` the only failure is `k = 10`. The hypothesis `13 ≠ k+1` excludes `k = 12`.
- `k_eight`: `b 9 n ≤ b 8 n` for `n ≠ 9`.
- `line`: for `k ≥ 3`, `b k (k+3) = 5 ∧ b (k+1)(k+3) = ⌊(k+3)/2⌋`.
- `fails_at_line_iff`: for `k ≥ 3`, failure at `n = k+3` holds iff `9 ≤ k`, for k of either parity. This is consistent with `line`.
- `fails_at_line` covers even `k ≥ 10`.
- `bands`: for even `k` in `[8, 60]` and `n ≠ k+1`, `b k n < b (k+1) n ↔ k+3 ≤ n ∧ (n−k)` odd `∧ n−k ≤ cmax k`. Since `cmax 8 = 0`, k = 8 has no failures, which agrees with `k_eight`.

**Complement decomposition (`compB*`, `img01`).**
- `compB`: for `c ≤ H` and `1 ≤ H`, `b H (H+c) = [c even]·Plin H c + Rrow (H%2) c + Ccount c` in ℤ.
- `compB_sharp` covers `H = c−1` (with `c ≥ 2`) and adds `+1` when c is even and `−1` when c is odd.
- `compB_even_affine`: for even c, `b (H+2)(H+2+c) = b H (H+c) + p(c/2)`.
- `compB_odd_parity`: for odd c, the two sides are equal, in Nat. There is no explicit `1 ≤ H`, but odd c forces `H ≥ 1`.
- `img01_eq` needs `max c 1 ≤ H`. `endpointCheck_iff` makes the Boolean check equivalent to the Prop.
- `Plin_even` and `Plin_odd` hold for **all** c, using `c/2`. `compB` itself multiplies `Plin` by `if c % 2 = 0 then … else 0`.
- Closed forms: `cArr_eq`, `rArr_eq` (needs `ε ≤ 1`), `lArr_eq`, `oArr_eq`, `altArr_eq`, `pArr_eq` (needs `s ≤ m`), `Ccol_eq_Ccount`, `Tcount_eq_sum_tau` and `mul_pcount_eq_sum_sigma`.
- Inequalities:
  - `Ccount_odd_le`, `Rrow_one_le_zero`, `Rrow_odd_excess_le`
  - `eight_T_le`: `8T ≤ (s+199)p`
  - `five_T_lt`: `5T < s·p` for `s ≥ 332`, strict
  - `tau_sigma_head`: `tauSigmaExcess 63 = 199`
  - `tau_sigma_tail`: `8τ ≤ σ` for `j ≥ 64`
  - `pcount_mono`

**The near-diagonal regime (`compD*`).**
- `compD` and `compD_of_endpoints`: for even `k ≥ 20` and `1 ≤ c ≤ k`, failure holds iff c is odd. **`c = 1` (that is, `n = k+1`) is included.** `compD_of_endpoints` also assumes `CompDEndpointAt c`.
- `compD_even` and `compD_even_of_endpoints` require `k % 2 = 0`, `c % 2 = 0`, `2 ≤ c` and `c ≤ k`, and conclude a non-strict `≤`. There is no explicit `2 ≤ k`.
- `compD_even_step` and `compD_odd_step` shift k by 2 and change the difference by `±p(⌊c/2⌋)`. The casts go to a ring with true subtraction.
- `compD_diag` and `compD_diag_of_endpoints` are stated with `m ≥ 9`, at `k = 2m+2`, `n = 4m+3`.
- `compD_odd_endpoint` and `compD_even_endpoint` need `s ≥ 332`.
- `compD_endpoint_le19` covers `c ≤ 19`. `compD_endpoint` holds for **every** `c`, so the `_of_endpoints` hypotheses can always be discharged.

**Series identities.**
- `b_eq_conv_ratio` (needs `H ≥ 1`), `qodd_eq_conv_qBig`, `conv_qBig_Gmaj` (needs `k ≥ 1`) and `Gser_five : Gser 5 = Gmaj` (equality of functions).
- `grid_collapse : gridArm = gridRef`.
- `alt_binom_pow`: for `j < d`, `Σ (−1)^r C(d,r) r^j = 0`. The target ring is not printed and `0^0 = 1`.
- `beta_sum` is an identity over ℚ; all of its denominators are at least 1.
- `laurent_Da`, `laurent_De` and `laurent_Df` hold for all `k ≥ 1` over ℚ, with sign `s = (−1)^k`.

**Majorant and tail certificates.**
- `compC_maj_of_Gmaj` (needs `k ≥ 1`, and `Gmaj ≥ 0` up to n) concludes `2k(k+1)(b_k − b_{k+1}) ≤ C·qodd n − Qsum n`.
- `nonneg_of_bdiff_cert` is a generic nonnegativity certificate. It needs `1 ≤ h ≤ B`, a tail condition on `bdiffIter h r`, window conditions for `1 ≤ t < r`, and a prefix condition.
- These hold for **all k, including 0**: `tail_decomp`, `tail_residue` (no `i < h` restriction), `htail_of_tail_checks` and `Gser_nonneg_of_tail_checks`.
- `tail_decomp_Gmaj` (no hypotheses) and `tail_residue_Gmaj` fix `h = 315`, `u = 5`.
- `compC_maj_of_tail_checks` adds `1 ≤ k`.
- `Gser_nonneg_of_tail_checks` uses `u − 1` and `B − h`, both truncating. It has no explicit `h ≤ B`, but `u·h + tailNumDeg k ≤ B` with `u ≥ 1` implies it.
- `compC_tail_neg` (strict conclusion) and `compC_neg_set` (a biconditional that characterizes the failure set) need `J+32 ≤ M` and log-concavity of `qodd` on `[33, n)`.
- `qodd_ratio_mono` and `qodd_pos` support them.
- In `compC_neg_set`, `∧` binds tighter than `∨`, so the set is `{k+1 ≤ n ≤ k+c0, (n−k) odd} ∪ {n ≥ Nstar}`.

**Real and ordered-field analysis.**
- The polymorphic theorems quantify over any α with the six instances `[Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]`. Their lower bounds on k:
  - `0 < k`: `Fk_quadratic` (also `y ≠ 0`), `nstar_coeff`, `crossing_main` (also `y ≠ 0`; uses `eqD*` at `s = −1`)
  - `2 ≤ k`: `Fk_y2`
  - `3 ≤ k`: `Fk_half_pos` (strict `0 < Fk k c (1/2)`)
  - `4 ≤ k`: `Fk_slope`, which has **no hypothesis on c**
  - `5 ≤ k`: `Fk_y2_small` (`|Fk(y2)| ≤ 1/k³`, non-strict) and `root_near_y2` (`|y − y2| ≤ 2/k³` for roots `y ≥ 1/2`)
- Where c is constrained, the hypothesis is `0 ≤ c ≤ 1`.
- `FkReal_unique_root` (`k ≥ 5`): there is a unique zero on all of `[1/2, ∞)`, and it lies in `[1/2, 1]`.
- `compC_asymp`:
  - It asserts `∃ k0 C_W C_N` with `5 ≤ k0`, `0 < C_W` and `0 < C_N`. It has no leading universal binders.
  - **It applies only to odd k with `k ≥ k0`.** For each such k there is the unique root y0 in `[1/2, 1]`.
  - Below the window, `1/2 ≤ crossingY` and `crossingY < y0 − C_W/k³` give the strict `b(k+1) n < b k n`.
  - Above the window, `crossingY > y0 + C_W/k³` gives the strict `b k n < b(k+1) n`, with no 1/2 bound.
  - There is an `Nstar ≥ 1` with: non-strict `≤` at `Nstar−1`, strict `<` for all `n ≥ Nstar`, and window bounds on `crossingY` at `Nstar−1` and at `Nstar`.
  - Finally, `|Nstar/(π²/12·k³(k+1)) − (1 − (7/12 + 6/π²)/k²)| ≤ C_N/k³`. This matches `nstar_coeff` at `c = 3/π²`.
  - The constants are only asserted to exist; no values are given.

## 4. Review of the 133 kernel footguns

- **`division_operator` (41).**
  - Nat floor division: `Fcount`, `Plin*`, `cArr`, `compB_even_affine`, `compD_*_step`, `divX`, `divXNeg`, `line`, `ratio`, `ratioNum`, `tailNumAt`, `tailNumDeg`, `tailTermDeg`, `tailPer`, `tailPhi`, `tailSlope`, `laurentA`, `laurentF`. These are intended floors. `divX 0` and `divXNeg 0` act as the identity because `n/0 = 0`; every caller in the theorems uses a divisor `≥ 1`. `(n−D)/2` in `ratioNum` is exact under its parity guard.
  - Int division: `Plin`, `img01`, `oArr`. Division by 2 is Euclidean, which is floor for divisor 2. Odd numerators therefore round down, and that matters only if the numerators can be odd; `oArr_eq` and `img01_eq` pin the values.
  - Rat, Real and generic-field division: `laurent*`, `beta_sum`, `eqD*`, `Fk*`, `y2`, `nstar_coeff`, `root_near_y2`, `crossing_main`, `FkReal*`, `crossingY`, `compC_asymp`. Division by zero would give 0. The theorems guard with `0 < k`, `y ≠ 0`, or `k ≥ 2,3,4,5`. Two theorems carry no `y ≠ 0`:
    - `Fk_slope` and `root_near_y2` need `y ≥ 1/2`, which excludes `y = 0`.
    - `FkReal_unique_root` quantifies over `y ≥ 1/2` only.
  - No vacuity found.
- **`junk_value_api` (1).** `Real.sqrt` in `crossingY`. The argument `12n/π²` is always at least 0, so the junk branch is never reached.
- **`modulo_operator` (47).** These are parity tests `% 2` and divisibility tests: `tauL`, `sigmaL`, `doddL`, `gridRef` (modulus `l+d+1 ≥ 1`), `tailGeo` (modulus `2t+1 ≥ 1` everywhere it is used) and `tailPhiSum` (`j % tailPer`, with `tailPer ≥ 1` since `s ≥ 1`). The hypotheses `h % (2t+1) = 0` encode divisibility. No `% 0` case occurs in any theorem.
- **`nat_truncating_sub` (44).**
  - In the definitions, the subtractions are exact by construction or guarded: `conv`, `divX`, `bdiff`, `mulOneMinus`, `gridArm`, `rArr`, `sArr`, `cArr`, `Ccol`, `Rrow`, `lArr`, `tauConv`, `sigmaConv`, `cells`, `hook` on sorted lists, `ratio`, `ratioNum` (with `r(r−1) = 0` at r = 0), `laurentA`, `laurentF`, `endpointCheck`.
  - Truncation is intentional in two places: `tauSigmaExcess` takes a positive part, and `rArr`'s `1−ε` is 0 for `ε ≥ 1`. In `qWindow`, `M − j` would truncate if `J > M`, but the theorems assume `J + 32 ≤ M`. In `colRest`, `cornerRest` and `rowRest`, `a − 1` and `j − 1` are exact on positive parts and `j ≥ 2`.
  - In the theorems: `n − hook` in the `outside_*` theorems is meaningful because a hook is at most n for a cell. `n − k` in `bands` and `compC_neg_set` sits under `k+3 ≤ n` or `k+1 ≤ m`. The following are all exact under their hypotheses: `c − 1` and `2c − 1` with `c ≥ 2`; `Nstar − 1` with `Nstar ≥ 1`; `u − 1` with `u ≥ 1`; `B − h` with `h ≤ B` stated or implied; `r − 1` with `r ≥ 33`; `m − j` and `n − j` with `j < m ≤ n`.
  - One reading point: in `compC_neg_set`, the hypothesis `(m − k) % 2 = 1` is only evaluated inside a conjunction with `k+1 ≤ m`, so truncation does not affect it.
- Net: none of the 133 flags makes a theorem vacuous or changes the evident intended meaning. The intentional truncations are `tauSigmaExcess`, `rArr`'s `1−ε`, and `minUpTo f 0 = f 0`.
