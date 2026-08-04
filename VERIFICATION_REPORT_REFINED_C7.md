# Refined `C₇` Lean verification report

Verification date: 2026-08-04

## Pinned environment

- Upstream source commit:
  `26391d014c4c4429b8d93c22cfb764440b523b64`
- Lean: `v4.32.2`
- Mathlib: `v4.32.2` (pinned by `lake-manifest.json`)

## Regeneration check

Running `python generate_refined_lean_certificate.py` reported:

```text
nodes 17 selected 1249 M 4091821851702191510235284759645028044170283411948823593141574697639799677014073649687808613587715829633
```

Before and after regeneration, the two generated source hashes agreed exactly:

```text
fef85a1c11a36c4b2489cee82d439df527ea2eea051549f02b5cd938b2a4e6b7  ShannonBounds/RefinedC7Data.lean
c9af1c374f196fb2720e08f02a38171a1cc099fa909ebb5856990181ff9d0918  ShannonBounds/RefinedC7.lean
```

## Lean checks

The focused build completed with exit code 0:

```text
Built ShannonBounds.CellCertificate
Built ShannonBounds.RefinedC7Data
Built ShannonBounds.RefinedC7
Build completed successfully (2051 jobs).
```

The complete default target also completed with exit code 0:

```text
Built ShannonBounds
Build completed successfully (2104 jobs).
```

A source audit over the three new theorem modules found no occurrence of
`sorry` or `axiom`. `lake env lean AuditRefinedC7.lean` completed with exit code
0 and reported only the standard logical axioms used by Mathlib plus the
expected `native_decide` proof constants.

## Certified theorem chain

1. `selectedCard` proves that the terminal typed family has exactly 1,249 cells.
2. `selectedIndependentCheck` proves its conservative conflict matrix is
   pairwise false off the diagonal.
3. `selectedWeight` proves its exact expanded weight is `M` above.
4. `alpha_strongPower_ge` proves `M ≤ α(C₇^⊠200)`.
5. `shannonCapacity_cycleGraph_ge` gives the exact 200th-root bound.
6. `shannonCapacity_cycleGraph_7_ge` proves the safe decimal statement
   `3.258814076513336094 ≤ Θ(C₇)` by an integer power comparison.
