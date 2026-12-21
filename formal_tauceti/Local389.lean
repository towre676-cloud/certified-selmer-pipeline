module

public import Cohomology389
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SemilocalComparison
import Mathlib.Tactic.NormNum

public section
noncomputable section
open scoped NumberField
open IsDedekindDomain
namespace CertifiedSelmer.Cohomology389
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
 theorem rationalPlace389_valuation_prime : rationalPlace389.valuation ℚ (389 : ℚ) = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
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
 theorem rationalPlace389_valuation_discriminant : rationalPlace389.valuation ℚ (99584 : ℚ) = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [show (99584 : ℚ) = 2 ^ 8 * 389 by norm_num, map_mul, map_pow, rationalPlace389_valuation_two, rationalPlace389_valuation_prime, one_pow, one_mul]

local notation "Q389" => HeightOneSpectrum.adicCompletion ℚ rationalPlace389
local notation "O389" => HeightOneSpectrum.adicCompletionIntegers ℚ rationalPlace389

theorem divisionCubic_discriminant : W.toAffine.f.discr = 99584 := by
  rw [WeierstrassCurve.Affine.discr_f]
  norm_num [W]

private theorem rationalPlace389_integral (n : ℤ) :
    rationalPlace389.valuation ℚ (n : ℚ) ≤ 1 := by
  have h := rationalPlace389.valuation_le_one (n : 𝓞 ℚ)
  simpa only [map_intCast] using h

/-- The entire local Kummer image at 389 is unramified, including nonintegral
coordinates and local two-torsion. This uses the general semilocal theorem. -/
theorem range_mu_at_389_unramified :
    (WeierstrassCurve.Affine.μ (W := (W.baseChange Q389).toAffine)).range ≤
      (W.baseChange Q389).toAffine.selmerGroupA O389 ∅ := by
  apply W.toAffine.range_μ_le_selmerGroupA_empty (v := rationalPlace389)
  · exact rationalPlace389_integral 4
  · exact rationalPlace389_integral (-32)
  · exact rationalPlace389_integral 16
  · rw [divisionCubic_discriminant, rationalPlace389_valuation_discriminant]
    exact le_rfl

/-- Every global squareclass satisfying the local 389 Kummer condition restricts
there to an unramified class. This is not limited to the four known points. -/
theorem local_condition_at_389_unramified {m : W.toAffine.M}
    (hm : m ∈ W.toAffine.localCondition Q389) :
    W.toAffine.localRes Q389 m ∈ (W.baseChange Q389).toAffine.selmerGroupA O389 ∅ :=
  range_mu_at_389_unramified ((W.toAffine.mem_localCondition_iff Q389).mp hm)

end CertifiedSelmer.Cohomology389
