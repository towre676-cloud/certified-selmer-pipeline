import GlobalKummer389
import LocalConditions389

/-! The actual field squareclasses of the four rational point values. These are
explicit descent classes; the comparison with Galois H¹ is not imported here. -/

noncomputable section
namespace CertifiedSelmer.Mathlib389.CubicField

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

def fieldSquares : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range

abbrev FieldSquareclasses := Kˣ ⧸ fieldSquares

def explicitClass (a : K) (ha : a ≠ 0) : FieldSquareclasses :=
  QuotientGroup.mk (Units.mk0 a ha)

def rationalSquares : Subgroup ℚˣ := (powMonoidHom 2 : ℚˣ →* ℚˣ).range

/-- The field norm on actual multiplicative squareclasses. -/
def fieldSquareclassNorm : FieldSquareclasses →* ℚˣ ⧸ rationalSquares :=
  QuotientGroup.map fieldSquares rationalSquares (Units.map (Algebra.norm ℚ)) (by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map (Algebra.norm ℚ) u, (map_pow _ _ _).symm⟩)

theorem fieldSquareclassNorm_eq_one {a : K} (ha : a ≠ 0)
    (hn : IsSquare (Algebra.norm ℚ a)) : fieldSquareclassNorm (explicitClass a ha) = 1 := by
  obtain ⟨q, hq⟩ := hn
  have hq0 : q ≠ 0 := by
    intro h
    have hn0 : Algebra.norm ℚ a ≠ 0 := (Algebra.norm_eq_zero_iff).not.mpr ha
    exact hn0 (by simpa [h] using hq)
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨Units.mk0 q hq0, ?_⟩
  apply Units.ext
  change q ^ 2 = Algebra.norm ℚ a
  simpa [pow_two] using hq.symm

/-- Norm-kernel membership supplies the square-norm hypothesis used by the arithmetic reduction. -/
theorem fieldSquareclassNorm_eq_one_iff {a : K} (ha : a ≠ 0) :
    fieldSquareclassNorm (explicitClass a ha) = 1 ↔ IsSquare (Algebra.norm ℚ a) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).mp h
    have hc := congrArg (fun v : ℚˣ ↦ (v : ℚ)) hu
    change (u : ℚ) ^ 2 = Algebra.norm ℚ a at hc
    exact ⟨(u : ℚ), by simpa [pow_two] using hc.symm⟩
  · exact fieldSquareclassNorm_eq_one ha

theorem explicitClass_eq_of_mul_square {a b z : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : z ≠ 0) (h : a * z ^ 2 = b) : explicitClass a ha = explicitClass b hb := by
  apply QuotientGroup.eq.mpr
  refine ⟨Units.mk0 z hz, ?_⟩
  apply Units.ext
  change z ^ 2 = a⁻¹ * b
  rw [← h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

def chosenPointClass (i : Fin 4) : FieldSquareclasses :=
  explicitClass (descentValue (descentPoint i)) (descentValue_chosen_ne_zero i)

/-- The integral-unit representatives and the actual rational point values give the same classes. -/
theorem chosenPointClass_eq_representative (i : Fin 4) :
    chosenPointClass i = explicitClass (descentRepresentative i : K)
      (NumberField.Units.coe_ne_zero _) := by
  obtain ⟨z, hz, he⟩ := representative_has_global_point i
  exact (explicitClass_eq_of_mul_square _ _ hz he).symm

/-- The four point classes belong to the cubic étale norm kernel. -/
theorem chosenPointClass_mem_norm_kernel (i : Fin 4) :
    chosenPointClass i ∈ fieldSquareclassNorm.ker := by
  rw [MonoidHom.mem_ker, chosenPointClass_eq_representative]
  apply fieldSquareclassNorm_eq_one
  have hn : unitNorm (descentRepresentative i) = 1 := by
    fin_cases i <;> simp [descentRepresentative]
  have hnorm : Algebra.norm ℚ (descentRepresentative i : K) = 1 := by
    rw [← coe_unitNorm, hn]
    rfl
  rw [hnorm]
  exact ⟨1, by simp⟩

/-- Square norm supplies the missing dyadic parity; only the other primes remain as hypotheses. -/
theorem global_point_of_even_away_dyadic {a : K} (ha : a ≠ 0)
    (hn : IsSquare (Algebra.norm ℚ a))
    (he : ∀ v : HeightOneSpectrum (𝓞 K), v ≠ dyadicPlace →
      Even (FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ a))) :
    ∃ (i : Fin 4) (z : K), z ≠ 0 ∧ a * z ^ 2 = descentValue (descentPoint i) := by
  apply global_point_of_even_valuations ha hn
  intro v
  by_cases hv : v = dyadicPlace
  · subst v
    exact dyadic_even_of_square_norm ha hn
  · exact he v hv

/-- Equality is in the genuine multiplicative squareclass quotient of K, not a label set. -/
theorem explicitClass_eq_chosen_of_even_away_dyadic {a : K} (ha : a ≠ 0)
    (hn : IsSquare (Algebra.norm ℚ a))
    (he : ∀ v : HeightOneSpectrum (𝓞 K), v ≠ dyadicPlace →
      Even (FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ a))) :
    ∃ i : Fin 4, explicitClass a ha = chosenPointClass i := by
  obtain ⟨i, z, hz, h⟩ := global_point_of_even_away_dyadic ha hn he
  exact ⟨i, explicitClass_eq_of_mul_square ha _ hz h⟩

/-- The final arithmetic interface consumes norm-kernel membership and parity away from 2. -/
theorem explicitClass_eq_chosen_of_norm_kernel {a : K} (ha : a ≠ 0)
    (hn : explicitClass a ha ∈ fieldSquareclassNorm.ker)
    (he : ∀ v : HeightOneSpectrum (𝓞 K), v ≠ dyadicPlace →
      Even (FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ a))) :
    ∃ i : Fin 4, explicitClass a ha = chosenPointClass i :=
  explicitClass_eq_chosen_of_even_away_dyadic ha
    ((fieldSquareclassNorm_eq_one_iff ha).mp hn) he

end CertifiedSelmer.Mathlib389.CubicField
