module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.EtaleTwoDescent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! The cohomological descent comparison specialized to the scaled model of 389a1.
This project deliberately has a separate modern dependency pin. It does not yet
import the older project's maximal-order, class-number or valuation proofs. -/

@[expose] public section
noncomputable section
namespace CertifiedSelmer.Cohomology389

open WeierstrassCurve Polynomial
open TauCeti
open TauCeti.ContCohomology
open scoped Classical
local instance : DecidableEq ℚ := Classical.decEq ℚ

def original : WeierstrassCurve ℚ := ⟨0, 1, 1, -2, 0⟩
def W : WeierstrassCurve ℚ := ⟨0, 4, 0, -32, 16⟩

def scale : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 0, 0, -1 / 2⟩

theorem scale_original : scale • original = W := by
  ext <;> norm_num [scale, original, W, WeierstrassCurve.variableChange_def]

theorem discriminant_W : W.Δ = 1593344 := by
  norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance : W.IsElliptic := ⟨by rw [discriminant_W]; norm_num⟩
instance : W.toAffine.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem hTwo : IsUnit ((2 : ℕ) : ℚ) := by norm_num

def pointP : W.toAffine.Point := .some (x := 0) (y := 4) (by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, W])
def pointQ : W.toAffine.Point := .some (x := 4) (y := 4) (by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, W])
def pointR : W.toAffine.Point := .some (x := -8) (y := -4) (by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, W])

def chosen (i : Fin 4) : W.toAffine.Point := ![0, pointP, pointQ, pointR] i
def chosenExplicit (i : Fin 4) : W.toAffine.M := W.toAffine.μ₀ (chosen i)

/-- The four values are 1 and the x-T descent classes at 0, 4 and -8. -/
theorem chosenExplicit_coordinates (i : Fin 4) :
    chosenExplicit i = ![1, W.toAffine.μX 0, W.toAffine.μX 4, W.toAffine.μX (-8)] i := by
  fin_cases i <;> simp [chosenExplicit, chosen, pointP, pointQ, pointR]

/-- Actual H¹ Kummer classes, compared with the explicit étale-algebra descent map. -/
theorem chosen_cohomological_kummer_comparison (i : Fin 4) :
    TauCeti.TwoDescent.cohomologicalMap W hTwo
      (.ofAdd (W.kummerMap 2 hTwo (chosen i))) = chosenExplicit i :=
  TauCeti.TwoDescent.cohomologicalMap_kummerMap W hTwo (chosen i)

/-- Local membership follows from the global point for every extension field. -/
theorem chosenExplicit_local (i : Fin 4) (L : Type*) [Field L] [Algebra ℚ L] :
    chosenExplicit i ∈ W.toAffine.localCondition L := by
  apply W.toAffine.range_μ_le_localCondition L
  exact ⟨Multiplicative.ofAdd (chosen i), W.toAffine.μ_apply (chosen i)⟩

/-- The norm-kernel theorem instantiated for the actual scaled 389a1 model. -/
theorem range_cohomologicalMap_eq_norm_kernel :
    (TauCeti.TwoDescent.cohomologicalMap W hTwo).range = W.toAffine.normM.ker :=
  TauCeti.TwoDescent.range_cohomologicalMap_eq_ker_normM W hTwo

theorem chosenExplicit_mem_norm_kernel (i : Fin 4) :
    chosenExplicit i ∈ W.toAffine.normM.ker := by
  rw [← range_cohomologicalMap_eq_norm_kernel]
  exact ⟨.ofAdd (W.kummerMap 2 hTwo (chosen i)), chosen_cohomological_kummer_comparison i⟩

/-- For this curve, explicit local Kummer membership is equivalent to cohomological membership. -/
theorem cohomologicalMap_mem_range_iff
    (c : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 2)) :
    TauCeti.TwoDescent.cohomologicalMap W hTwo (.ofAdd c) ∈
        (Affine.μ (W := W.toAffine)).range ↔ c ∈ (W.kummerMap 2 hTwo).range :=
  TauCeti.TwoDescent.cohomologicalMap_mem_range_μ_iff W hTwo

end CertifiedSelmer.Cohomology389
