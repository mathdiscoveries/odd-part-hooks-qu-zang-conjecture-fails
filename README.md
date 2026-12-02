# Refuting Qu-Zang Conjecture 1.7 on Odd-Part Partition Hooks: Exact Failure Bands, Complement Laws, and Crossings

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

Palomar’s comparison selects 83 theorems. These cover 12 of the companion paper’s 13 main results and 10 of its 11 abstract claims unconditionally in pure-kernel Lean 4 — including the full near-band parity law (`Spec.compD`, discharging all 644 finite endpoint signs `20 <= c <= 663` in the kernel) and the full uniform odd-`k` crossing asymptotic (`Spec.compC_asymp`, proved unconditionally via Cauchy saddle-point analysis without external Dong–Ji asymptotics). Only the six finite odd-hook classifications (`thm:compC-finite`, odd `3 <= k <= 13`) remain conditional on external C+GMP/Python certificates and Dong–Ji log-concavity; see `BARRIERS.md`.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/odd-part-hooks-qu-zang-conjecture-fails
- **Repository:** https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
