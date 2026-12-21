module

public import Cohomology389
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SemilocalComparison
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open scoped NumberField
open scoped Classical
open IsDedekindDomain
namespace CertifiedSelmer.Cohomology389

/-- The genuine cohomological Selmer group and explicit Selmer group for this curve,
with all finite completions and an arbitrary specified family of additional places. -/
def selmerComparison {ι : Type*} (Loc : ι → Type*)
    [∀ i, Field (Loc i)] [∀ i, Algebra ℚ (Loc i)]
    (tauV : (v : HeightOneSpectrum (𝓞 ℚ)) →
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (tauL : (i : ι) → SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (Loc i)) :
    (W.selmerGroup tauV 2 ⊓ W.selmerGroup tauL 2).toSubgroup ≃*
      W.toAffine.selmerGroup₂ (𝓞 ℚ) Loc :=
  W.selmerGroupTwoMulEquivSelmerGroup₂ hTwo (𝓞 ℚ) Loc tauV tauL

/-- All finite places of Q together with its real place. -/
def rationalSelmerComparison
    (tauV : (v : HeightOneSpectrum (𝓞 ℚ)) →
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (tauReal : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ) :=
  selmerComparison (fun _ : Unit ↦ ℝ) tauV (fun _ ↦ tauReal)

private theorem prime389 : Prime (389 : 𝓞 ℚ) := by
  apply (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp
  rw [map_ofNat]
  exact Nat.prime_iff_prime_int.mp (by norm_num)
def rationalPlace389 : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {389}
  isPrime := (Ideal.span_singleton_prime prime389.ne_zero).mpr prime389
  ne_bot := by
    intro h
    exact prime389.ne_zero (Ideal.span_singleton_eq_bot.mp h)
theorem rationalPlace389_valuation_prime :
    rationalPlace389.valuation ℚ (389 : ℚ) =
      ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have hc : (389 : ℚ) = algebraMap (𝓞 ℚ) ℚ 389 := by rw [map_ofNat]
  rw [hc, rationalPlace389.valuation_of_algebraMap]
  exact rationalPlace389.intValuation_singleton prime389.ne_zero rfl
theorem rationalPlace389_valuation_two : rationalPlace389.valuation ℚ (2 : ℚ) = 1 := by
  have hc : (2 : ℚ) = algebraMap (𝓞 ℚ) ℚ 2 := by rw [map_ofNat]
  rw [hc, rationalPlace389.valuation_of_algebraMap]
  apply le_antisymm (rationalPlace389.intValuation_le_one 2)
  apply le_of_not_gt
  intro h
  have hm := (rationalPlace389.intValuation_lt_one_iff_mem 2).mp h
  change (2 : 𝓞 ℚ) ∈ Ideal.span {389} at hm
  rw [Ideal.mem_span_singleton] at hm
  have hd := map_dvd Rat.ringOfIntegersEquiv hm
  rw [map_ofNat, map_ofNat] at hd
  norm_num at hd
theorem rationalPlace389_valuation_discriminant :
    rationalPlace389.valuation ℚ (99584 : ℚ) =
      ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [show (99584 : ℚ) = 2 ^ 8 * 389 by norm_num, map_mul, map_pow,
    rationalPlace389_valuation_two, rationalPlace389_valuation_prime, one_pow, one_mul]

local notation "Q389" => HeightOneSpectrum.adicCompletion ℚ rationalPlace389
local notation "O389" => HeightOneSpectrum.adicCompletionIntegers ℚ rationalPlace389

theorem divisionCubic_discriminant : W.toAffine.f.discr = 99584 := by
  rw [WeierstrassCurve.Affine.discr_f]
  norm_num [W]

private theorem valuation_integral (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  have h := v.valuation_le_one (n : 𝓞 ℚ)
  simpa only [map_intCast] using h

private theorem valuation_one_of_not_mem (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ)
    (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) : v.valuation ℚ (n : ℚ) = 1 := by
  have hc : algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ) = (n : ℚ) := map_intCast _ _
  rw [← hc, v.valuation_of_algebraMap]
  exact le_antisymm (v.intValuation_le_one _) (le_of_not_gt fun h ↦
    hn ((v.intValuation_lt_one_iff_mem _).mp h))

private theorem valuation_389_lower_bound (v : HeightOneSpectrum (𝓞 ℚ)) :
    WithZero.exp (-1 : ℤ) ≤ v.valuation ℚ (389 : ℚ) := by
  by_cases hm : (389 : 𝓞 ℚ) ∈ v.asIdeal
  · have he : rationalPlace389 = v := HeightOneSpectrum.ext
      (rationalPlace389.isMaximal.eq_of_le v.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hm))
    rw [← he, rationalPlace389_valuation_prime]
  · have hv := valuation_one_of_not_mem v 389 hm
    norm_num only [Int.cast_ofNat] at hv
    rw [hv]
    exact WithZero.coe_le_coe.mpr (show (Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) ≤ 1
      from by decide)

def dyadicPlaces : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | (2 : 𝓞 ℚ) ∈ v.asIdeal}

/-- Every odd place is effectively good for this full 2-descent, including 389. -/
theorem range_mu_at_odd_place_unramified (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (2 : 𝓞 ℚ) ∉ v.asIdeal) :
    (WeierstrassCurve.Affine.μ (W :=
      (W.baseChange (v.adicCompletion ℚ)).toAffine)).range ≤
      (W.baseChange (v.adicCompletion ℚ)).toAffine.selmerGroupA
        (v.adicCompletionIntegers ℚ) ∅ := by
  apply W.toAffine.range_μ_le_selmerGroupA_empty (v := v)
  · exact valuation_integral v 4
  · exact valuation_integral v (-32)
  · exact valuation_integral v 16
  · have htwo := valuation_one_of_not_mem v 2 hv
    norm_num only [Int.cast_ofNat] at htwo
    rw [divisionCubic_discriminant, show (99584 : ℚ) = 2 ^ 8 * 389 by norm_num,
      map_mul, map_pow, htwo, one_pow, one_mul]
    exact valuation_389_lower_bound v

/-- All Selmer classes, not just the known global images, are unramified away from 2. -/
theorem selmer_class_unramified_outside_two {ι : Type*} (Loc : ι → Type*)
    [∀ i, Field (Loc i)] [∀ i, Algebra ℚ (Loc i)] {m : W.toAffine.M}
    (hm : m ∈ W.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) :
    m ∈ W.toAffine.selmerGroupA (𝓞 ℚ) dyadicPlaces := by
  apply W.toAffine.mem_selmerGroupA_of_forall_localRes
  intro v hv
  have hlocal := ((W.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1 v
  exact range_mu_at_odd_place_unramified v hv
    ((W.toAffine.mem_localCondition_iff (v.adicCompletion ℚ)).mp hlocal)

/-- The entire local Kummer image at 389 is unramified, including nonintegral
coordinates and local two-torsion. This uses the general semilocal theorem. -/
theorem range_mu_at_389_unramified :
    (WeierstrassCurve.Affine.μ (W := (W.baseChange Q389).toAffine)).range ≤
      (W.baseChange Q389).toAffine.selmerGroupA O389 ∅ := by
  apply W.toAffine.range_μ_le_selmerGroupA_empty (v := rationalPlace389)
  · exact valuation_integral rationalPlace389 4
  · exact valuation_integral rationalPlace389 (-32)
  · exact valuation_integral rationalPlace389 16
  · rw [divisionCubic_discriminant, rationalPlace389_valuation_discriminant]

/-- Every global squareclass satisfying the local 389 Kummer condition restricts
there to an unramified class. This is not limited to the four known points. -/
theorem local_condition_at_389_unramified {m : W.toAffine.M}
    (hm : m ∈ W.toAffine.localCondition Q389) :
    W.toAffine.localRes Q389 m ∈ (W.baseChange Q389).toAffine.selmerGroupA O389 ∅ :=
  range_mu_at_389_unramified ((W.toAffine.mem_localCondition_iff Q389).mp hm)

end CertifiedSelmer.Cohomology389
