# Cohomological specialization for 389a1

This separate project specializes Tau Ceti's genuine Galois-cohomological descent
comparison to `W : Y² = X³ + 4X² − 32X + 16`. The original 389a1 equation
`y² + y = x³ + x² − 2x` is related by the admissible change
`(u,r,s,t) = (1/2,0,0,−1/2)`; the new coordinates are `X=4x, Y=8y+4`.
The four points are `O`, `(0,4)`, `(4,4)`, `(-8,-4)`.

The target comparison is the equality

```
cohomologicalMap W hTwo (ofAdd (W.kummerMap 2 hTwo P)) = W.toAffine.μ₀ P.
```

Here `kummerMap` takes values in actual continuous Galois H¹ with coefficients
in `W.TorsionCoeff 2`; `μ₀` takes values in the squareclasses of the actual
division étale algebra. The project also specializes equality of the range of
`cohomologicalMap` with `normM.ker` and local membership for the four global
point images over every extension field.

`Local389.lean` constructs the rational place `(389)` in `𝓞 ℚ`, proves
`v(2)=1` and `v(disc f)=exp(-1)` in the multiplicative valuation convention,
and applies `WeierstrassCurve.Affine.range_μ_le_selmerGroupA_empty` to the
scaled curve. Its target is unramifiedness of the entire local Kummer image,
and therefore of the restriction of every global class satisfying the local
389 Kummer condition. It includes local two-torsion and nonintegral coordinates
through the generic theorem, rather than adding them as hypotheses.

The stronger target `selmer_class_unramified_outside_two` applies to **every**
element of the explicit Selmer group. At any odd place, `v(2)=1`; since 389 is
prime in `𝓞 ℚ`, its valuation is either 1 or `exp(-1)`. Thus the cubic
discriminant `2^8·389` has valuation at least `exp(-1)` at every such place.
The local-image theorem and semilocal comparison put every Selmer class in
`A(S,2)`, with `S` precisely the primes containing 2. The two comparison
definitions specialize the genuine cohomological–explicit equivalence,
including the family of all finite completions together with the real place.

`ShaEndgame389.lean` uses the actual cohomological `shafarevichTateGroup`,
`selmerShaMap_surjective` and `exact_kummerSelmerMap_selmerShaMap`. It proves
the **conditional** endgame: surjectivity of `W.kummerSelmerMap` implies
`Sha[2]=0`, then every element killed by a power of two vanishes. Surjectivity
is an explicit outstanding hypothesis, not a proved fact about this pipeline.
This implication needs no finiteness assumption on the whole Sha group.

Pins: Lean `v4.38.0-rc1`, Mathlib
`59eeb892afd065d2c2235b764388c2ea2f47e00b`, and Tau Ceti
[`9417c6f053b8881b189573ee368b2d9a9610d05a`](https://github.com/TauCetiProject/TauCeti/tree/9417c6f053b8881b189573ee368b2d9a9610d05a)
(the `main-2026-12-20` snapshot). Tau Ceti is an external development, not merged
Mathlib. Its trusted artifact channel supplies dependencies; `replay.py` checks
the exact revisions and audits every named specialized declaration against
`propext`, `Classical.choice`, and `Quot.sound` only.

The old `formal_mathlib` project stays pinned to Lean 4.20.0. Its cubic-field,
maximal-order, class-number, unit-squareclass and dyadic-valuation proofs are
**not imported across this version boundary**. The following still require
formal integration: bringing its arithmetic proofs into the same kernel version,
identifying its normalized ideal counts with the field-factor valuations in
`selmerGroupA`, and applying the four-class reduction to prove global Kummer
surjectivity. The arithmetic-side squareclass transport already preserves norms
and `x−T` values; the modern side already supplies unramifiedness at every odd
place and the conditional Sha endgame. There is no assertion of a completed
Selmer upper bound, rank certification, or unconditional Sha vanishing here.

Replay:

```bash
cd formal_tauceti
lake exe cache get
LAKE_ARTIFACT_CACHE=true lake build +Cohomology389 +Local389 +ShaEndgame389
python3 replay.py
```

Primary declarations:

- [Comparison with Kummer](https://github.com/TauCetiProject/TauCeti/blob/9417c6f053b8881b189573ee368b2d9a9610d05a/TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/EtaleTwoDescent/Basic.lean)
- [Norm kernel](https://github.com/TauCetiProject/TauCeti/blob/9417c6f053b8881b189573ee368b2d9a9610d05a/TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/EtaleTwoDescent/NormKernel.lean)
- [Explicit and cohomological Selmer comparison](https://github.com/TauCetiProject/TauCeti/blob/9417c6f053b8881b189573ee368b2d9a9610d05a/TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/Selmer/EtaleTwoDescent.lean)
