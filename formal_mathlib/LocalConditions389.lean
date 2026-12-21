import ClassNumber389
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Local arithmetic for the 389a1 descent field. The dyadic parity theorem below
uses square norm and the unique residue-degree-one prime over 2. It does not
assert the remaining local Kummer conditions or a cohomological comparison. -/

noncomputable section
namespace CertifiedSelmer.Mathlib389.CubicField

open scoped NumberField nonZeroDivisors
open IsDedekindDomain
local instance : DecidableEq (HeightOneSpectrum (𝓞 K)) := Classical.decEq _

def dyadicPlace : HeightOneSpectrum (𝓞 K) where
  asIdeal := Ideal.span {betaInteger - 1}
  isPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [absNorm_betaInteger_sub_one]
    exact (Nat.irreducible_iff_nat_prime _).mpr Nat.prime_two)
  ne_bot := by
    intro h
    have hn := absNorm_betaInteger_sub_one
    rw [h, Ideal.absNorm_bot] at hn
    norm_num at hn

theorem dyadicPlace_absNorm : Ideal.absNorm dyadicPlace.asIdeal = 2 :=
  absNorm_betaInteger_sub_one

theorem dyadicPlace_unique (v : HeightOneSpectrum (𝓞 K))
    (h : (2 : 𝓞 K) ∈ v.asIdeal) : v = dyadicPlace := by
  apply HeightOneSpectrum.ext
  exact prime_over_two v.asIdeal v.isPrime h

theorem odd_absNorm_of_ne_dyadic (v : HeightOneSpectrum (𝓞 K))
    (hv : v ≠ dyadicPlace) : ¬ 2 ∣ Ideal.absNorm v.asIdeal := by
  classical
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  letI := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  letI := Fintype.ofFinite ((𝓞 K) ⧸ v.asIdeal)
  obtain ⟨p, hpchar, n, hp, hcard⟩ := FiniteField.card' ((𝓞 K) ⧸ v.asIdeal)
  letI := hpchar
  intro hd
  have hn : Ideal.absNorm v.asIdeal = p ^ (n : ℕ) := by
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      using hcard
  have hp2 : p = 2 := ((hp.eq_one_or_self_of_dvd 2
    (Nat.prime_two.dvd_of_dvd_pow (hn ▸ hd))).resolve_left (by decide)).symm
  subst p
  apply hv
  apply dyadicPlace_unique
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [map_ofNat] using (CharP.cast_eq_zero ((𝓞 K) ⧸ v.asIdeal) 2)

private def twoNorm : ℚ →*₀ ℚ where
  toFun := padicNorm 2
  map_zero' := padicNorm.zero
  map_one' := padicNorm.one
  map_mul' := padicNorm.mul

private def idealTwoNorm : FractionalIdeal (𝓞 K)⁰ K →*₀ ℚ :=
  twoNorm.comp FractionalIdeal.absNorm

private theorem idealTwoNorm_prime (v : HeightOneSpectrum (𝓞 K)) :
    idealTwoNorm (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) =
      if v = dyadicPlace then (2 : ℚ)⁻¹ else 1 := by
  classical
  change padicNorm 2 (FractionalIdeal.absNorm _) = _
  rw [FractionalIdeal.coeIdeal_absNorm]
  split_ifs with hv
  · rw [hv, dyadicPlace_absNorm]
    exact padicNorm.padicNorm_p_of_prime
  · exact (padicNorm.nat_eq_one_iff _).mpr (odd_absNorm_of_ne_dyadic v hv)

theorem idealTwoNorm_eq (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0) :
    idealTwoNorm I = (2 : ℚ) ^ (-FractionalIdeal.count K dyadicPlace I) := by
  classical
  let f (v : HeightOneSpectrum (𝓞 K)) :=
    (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v I
  have hf : (Function.mulSupport f).Finite := by
    have h := FractionalIdeal.finite_factors I
    rw [Filter.eventually_cofinite] at h
    apply h.subset
    intro v hv hz
    exact hv (by simp [f, hz])
  calc
    idealTwoNorm I = idealTwoNorm (∏ᶠ v, f v) := by
      rw [show (∏ᶠ v, f v) = I from
        FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI]
    _ = ∏ᶠ v, idealTwoNorm (f v) := idealTwoNorm.toMonoidHom.map_finprod hf
    _ = idealTwoNorm (f dyadicPlace) := finprod_eq_single _ _ (by
      intro v hv
      simp only [f, map_zpow₀, idealTwoNorm_prime, if_neg hv, one_zpow])
    _ = (2 : ℚ) ^ (-FractionalIdeal.count K dyadicPlace I) := by
      simp only [f, map_zpow₀, idealTwoNorm_prime, ite_true, inv_zpow, zpow_neg]

theorem dyadic_count_eq_norm_valuation {a : K} (ha : a ≠ 0) :
    FractionalIdeal.count K dyadicPlace (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) =
      padicValRat 2 (Algebra.norm ℚ a) := by
  have hn : Algebra.norm ℚ a ≠ 0 := (Algebra.norm_eq_zero_iff).not.mpr ha
  have h := idealTwoNorm_eq (FractionalIdeal.spanSingleton (𝓞 K)⁰ a)
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha)
  change padicNorm 2 (FractionalIdeal.absNorm _) = _ at h
  rw [FractionalIdeal.absNorm_span_singleton] at h
  have habs (q : ℚ) : padicNorm 2 |q| = padicNorm 2 q := by
    rcases le_total 0 q with hq | hq
    · rw [abs_of_nonneg hq]
    · rw [abs_of_nonpos hq, padicNorm.neg]
  rw [habs, padicNorm.eq_zpow_of_nonzero hn] at h
  have he := (zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2)
    (by norm_num : (2 : ℚ) ≠ 1)) h
  exact (neg_injective he).symm

theorem dyadic_even_of_square_norm {a : K} (ha : a ≠ 0)
    (hn : IsSquare (Algebra.norm ℚ a)) :
    Even (FractionalIdeal.count K dyadicPlace
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ a)) := by
  rw [dyadic_count_eq_norm_valuation ha]
  obtain ⟨q, hq⟩ := hn
  have hq0 : q ≠ 0 := by
    intro h
    have hn0 : Algebra.norm ℚ a ≠ 0 := (Algebra.norm_eq_zero_iff).not.mpr ha
    exact hn0 (by simpa [h] using hq)
  rw [hq, padicValRat.mul hq0 hq0]
  exact ⟨padicValRat 2 q, rfl⟩

/-- The double root and the distinct simple root of the scaled division cubic at 389. -/
theorem divisionCubic_mod389 :
    divisionCubic.map (Int.castRingHom (ZMod 389)) =
      (Polynomial.X + Polynomial.C 62) * (Polynomial.X - Polynomial.C 29) ^ 2 := by
  rw [map_ofNat Polynomial.C 62, map_ofNat Polynomial.C 29]
  norm_num [divisionCubic]
  have hz : (389 : Polynomial (ZMod 389)) = 0 := by
    rw [← map_ofNat Polynomial.C 389, show (389 : ZMod 389) = 0 by decide, map_zero]
  have hi (x : Polynomial (ZMod 389)) :
      x ^ 3 + 4 * x ^ 2 - 32 * x + 16 =
        (x + 62) * (x - 29) ^ 2 + 389 * (7 * x - 134) := by ring
  simpa only [hz, zero_mul, add_zero, sub_eq_add_neg] using hi Polynomial.X

/-- The exact cubic expansion at the singular residue; valid over any commutative ring. -/
theorem singular_lift_identity {R : Type*} [CommRing R] (t : R) :
    (29 + 389 * t) ^ 3 + 4 * (29 + 389 * t) ^ 2 - 32 * (29 + 389 * t) + 16 =
      389 * (69 + 389 * (7 * t + 91 * t ^ 2 + 389 * t ^ 3)) := by ring

/-- The singular branch exclusion works in any domain where 389 is prime and does not divide 69. -/
theorem no_point_at_singular_residue_of_prime {R : Type*} [CommRing R] [IsDomain R]
    (hp : Prime (389 : R)) (h69 : ¬ (389 : R) ∣ 69) (X Y : R)
    (h : Y ^ 2 = X ^ 3 + 4 * X ^ 2 - 32 * X + 16) : ¬ 389 ∣ X - 29 := by
  rintro ⟨t, ht⟩
  have hx : X = 29 + 389 * t := by linear_combination ht
  rw [hx, singular_lift_identity] at h
  have hy : (389 : R) ∣ Y := hp.dvd_of_dvd_pow ⟨_, h⟩
  obtain ⟨s, rfl⟩ := hy
  have he : (389 : R) * (389 * s ^ 2) =
      389 * (69 + 389 * (7 * t + 91 * t ^ 2 + 389 * t ^ 3)) := by
    convert h using 1; ring
  have hc := mul_left_cancel₀ hp.ne_zero he
  apply h69
  refine ⟨s ^ 2 - (7 * t + 91 * t ^ 2 + 389 * t ^ 3), ?_⟩
  linear_combination -hc

theorem no_integral_point_at_singular_residue (X Y : ℤ)
    (h : Y ^ 2 = X ^ 3 + 4 * X ^ 2 - 32 * X + 16) : ¬ 389 ∣ X - 29 :=
  no_point_at_singular_residue_of_prime
    (Nat.prime_iff_prime_int.mp (by norm_num)) (by norm_num) X Y h

local instance : Fact (Nat.Prime 389) := ⟨by norm_num⟩

/-- The singular branch is impossible for actual 389-adic integral points. -/
theorem no_padic_point_at_singular_residue (X Y : ℤ_[389])
    (h : Y ^ 2 = X ^ 3 + 4 * X ^ 2 - 32 * X + 16) : ¬ 389 ∣ X - 29 := by
  apply no_point_at_singular_residue_of_prime PadicInt.prime_p ?_ X Y h
  intro hd
  have hl := (PadicInt.norm_lt_one_iff_dvd (p := 389) (69 : ℤ_[389])).mpr hd
  have hi := (PadicInt.norm_int_lt_one_iff_dvd (p := 389) 69).mp hl
  norm_num at hi

end CertifiedSelmer.Mathlib389.CubicField
