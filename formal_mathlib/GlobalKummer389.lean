import UnitSquareclasses389

/-! Actual rational points realizing the four global descent representatives.
The explicit x-T value below uses X=4x, Y=8y+4 and assigns 1 to the identity.
Even valuations are consumed by the final theorem, not asserted for Selmer classes.
No cohomological comparison or homomorphism property is assumed here. -/

noncomputable section
namespace CertifiedSelmer.Mathlib389.CubicField

open WeierstrassCurve
open scoped NumberField nonZeroDivisors

def pointP : E.toAffine.Point := .some (x := 0) (y := 0) (by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, E])

def pointQ : E.toAffine.Point := .some (x := 1) (y := 0) (by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, E])

def pointR : E.toAffine.Point := .some (x := -2) (y := -1) (by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, E])

def descentValue : E.toAffine.Point → K
  | .zero => 1
  | @Affine.Point.some _ _ _ x _ _ => algebraMap ℚ K (4 * x) - theta

def descentPoint (i : Fin 4) : E.toAffine.Point := ![0, pointP, pointQ, pointR] i

def descentRepresentative (i : Fin 4) : (𝓞 K)ˣ :=
  ![1, descentUnitP, descentUnitQ, descentUnitP * descentUnitQ] i

theorem scaled_equation {x y : ℚ} (h : E.toAffine.Equation x y) :
    (8 * y + 4) ^ 2 = (4 * x) ^ 3 + 4 * (4 * x) ^ 2 - 32 * (4 * x) + 16 := by
  have he : y ^ 2 + y = x ^ 3 + x ^ 2 - 2 * x := by
    simpa [E, sub_eq_add_neg] using (Affine.equation_iff x y).mp h
  linear_combination 64 * he

theorem descentValue_P : descentValue pointP = encode FullDescent389.alphaP := by
  norm_num [descentValue, pointP, theta, encode, FullDescent389.alphaP] <;> ring

theorem descentValue_Q : descentValue pointQ = encode FullDescent389.alphaQ := by
  norm_num [descentValue, pointQ, theta, encode, FullDescent389.alphaQ] <;> ring

theorem descentValue_R : descentValue pointR = encode FullDescent389.alphaR := by
  norm_num [descentValue, pointR, theta, encode, FullDescent389.alphaR] <;> ring

theorem beta_sub_three_ne_zero : beta - 3 ≠ 0 := by
  intro h
  have hb : beta = 3 := sub_eq_zero.mp h
  have hc := beta_cubic
  rw [hb] at hc
  norm_num at hc

theorem descentValue_chosen_ne_zero (i : Fin 4) : descentValue (descentPoint i) ≠ 0 := by
  have hnP : encode FullDescent389.alphaP ≠ 0 := by
    intro h
    have hn := norm_encode FullDescent389.alphaP
    simp [h, FullDescent389.norm_alphaP] at hn
  have hnQ : encode FullDescent389.alphaQ ≠ 0 := by
    intro h
    have hn := norm_encode FullDescent389.alphaQ
    simp [h, FullDescent389.norm_alphaQ] at hn
  have hnR : encode FullDescent389.alphaR ≠ 0 := by
    intro h
    have hc := congrArg encode FullDescent389.chord_square
    simp only [encode_mul, encode_scale] at hc
    rw [h] at hc
    norm_num [encode, FullDescent389.one] at hc
  fin_cases i
  · change (1 : K) ≠ 0
    exact one_ne_zero
  · change descentValue pointP ≠ 0
    rwa [descentValue_P]
  · change descentValue pointQ ≠ 0
    rwa [descentValue_Q]
  · change descentValue pointR ≠ 0
    rwa [descentValue_R]

/-- Each of the four candidates has a rational point on its norm-cover. -/
theorem representative_has_global_point (i : Fin 4) :
    ∃ z : K, z ≠ 0 ∧
      (descentRepresentative i : K) * z ^ 2 = descentValue (descentPoint i) := by
  have hπ := beta_sub_three_ne_zero
  fin_cases i
  · exact ⟨1, one_ne_zero, by simp [descentRepresentative, descentPoint, descentValue]⟩
  · refine ⟨(beta - 3) ^ 2, pow_ne_zero _ hπ, ?_⟩
    change (descentUnitP : K) * ((beta - 3) ^ 2) ^ 2 = descentValue pointP
    rw [descentValue_P]
    calc
      _ = (beta - 3) ^ 4 * (descentUnitP : K) := by ring
      _ = _ := descentUnitP_normalizes
  · refine ⟨(beta - 3) ^ 2, pow_ne_zero _ hπ, ?_⟩
    change (descentUnitQ : K) * ((beta - 3) ^ 2) ^ 2 = descentValue pointQ
    rw [descentValue_Q]
    calc
      _ = (beta - 3) ^ 4 * (descentUnitQ : K) := by ring
      _ = _ := descentUnitQ_normalizes
  · obtain ⟨z, hz⟩ := (lift_cover FullDescent389.cover_product).2
    norm_num only [Int.cast_neg, Int.cast_ofNat] at hz
    have hv : (-8 : K) - theta = descentValue pointR := by
      norm_num [descentValue, pointR]
    rw [hv] at hz
    have hz0 : z ≠ 0 := by
      intro h
      have hn := descentValue_chosen_ne_zero (3 : Fin 4)
      change descentValue pointR ≠ 0 at hn
      exact hn (by simpa [h] using hz.symm)
    refine ⟨(beta - 3) ^ 4 * z, mul_ne_zero (pow_ne_zero _ hπ) hz0, ?_⟩
    change ((descentUnitP : K) * (descentUnitQ : K)) *
      ((beta - 3) ^ 4 * z) ^ 2 = descentValue pointR
    calc
      _ = ((beta - 3) ^ 4 * (descentUnitP : K)) *
          ((beta - 3) ^ 4 * (descentUnitQ : K)) * z ^ 2 := by ring
      _ = encode (FullDescent389.mul FullDescent389.alphaP FullDescent389.alphaQ) * z ^ 2 := by
        rw [descentUnitP_normalizes, descentUnitQ_normalizes, encode_mul]
      _ = _ := hz

/-- A global point for any nonzero square-norm representative whose finite valuations are even.
This theorem does not discharge the local hypotheses for Selmer classes. -/
theorem global_point_of_even_valuations {a : K} (ha : a ≠ 0)
    (hn : IsSquare (Algebra.norm ℚ a))
    (he : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      Even (FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ a))) :
    ∃ (i : Fin 4) (z : K), z ≠ 0 ∧ a * z ^ 2 = descentValue (descentPoint i) := by
  obtain ⟨i, b, hb, hab⟩ := four_descent_representatives ha hn he
  obtain ⟨c, hc, hcover⟩ := representative_has_global_point i
  refine ⟨i, c / b, div_ne_zero hc hb, ?_⟩
  change a = (descentRepresentative i : K) * b ^ 2 at hab
  rw [hab, div_pow]
  calc
    _ = (descentRepresentative i : K) * c ^ 2 := by
      rw [← mul_div_assoc, div_eq_iff (pow_ne_zero _ hb)]
      ring
    _ = _ := hcover

end CertifiedSelmer.Mathlib389.CubicField
