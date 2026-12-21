import KummerSquareclasses389

/-! Norm-compatible transport from division-algebra squareclasses to the cubic field.
This is the arithmetic-side adapter for the modern cohomological comparison. -/

noncomputable section
namespace CertifiedSelmer.Mathlib389.CubicField

abbrev DivisionAlgebra := AdjoinRoot (divisionCubic.map (algebraMap ℤ ℚ))
def divisionSquares : Subgroup DivisionAlgebraˣ :=
  (powMonoidHom 2 : DivisionAlgebraˣ →* DivisionAlgebraˣ).range
abbrev DivisionSquareclasses := DivisionAlgebraˣ ⧸ divisionSquares

private def divisionUnitsEquiv : DivisionAlgebraˣ ≃* Kˣ :=
  Units.mapEquiv divisionAlgebraEquiv.toMulEquiv

private theorem divisionSquares_map : divisionSquares.map divisionUnitsEquiv = fieldSquares := by
  ext u
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨divisionUnitsEquiv v, (map_pow _ _ _).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨divisionUnitsEquiv.symm v ^ 2, ⟨divisionUnitsEquiv.symm v, rfl⟩, ?_⟩
    change divisionUnitsEquiv (divisionUnitsEquiv.symm v ^ 2) = v ^ 2
    rw [map_pow, MulEquiv.apply_symm_apply]

def divisionSquareclassEquiv : DivisionSquareclasses ≃* FieldSquareclasses :=
  QuotientGroup.congr divisionSquares fieldSquares divisionUnitsEquiv divisionSquares_map

def divisionSquareclassNorm : DivisionSquareclasses →* ℚˣ ⧸ rationalSquares :=
  QuotientGroup.map divisionSquares rationalSquares (Units.map (Algebra.norm ℚ)) (by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map (Algebra.norm ℚ) u, (map_pow _ _ _).symm⟩)

/-- The algebra equivalence respects the norm on squareclasses. -/
theorem divisionSquareclassNorm_commutes (x : DivisionSquareclasses) :
    fieldSquareclassNorm (divisionSquareclassEquiv x) = divisionSquareclassNorm x := by
  refine Quotient.inductionOn' x ?_
  intro u
  apply congrArg QuotientGroup.mk
  apply Units.ext
  exact Algebra.norm_eq_of_algEquiv divisionAlgebraEquiv (u : DivisionAlgebra)

theorem divisionSquareclass_mem_norm_kernel_iff (x : DivisionSquareclasses) :
    divisionSquareclassEquiv x ∈ fieldSquareclassNorm.ker ↔
      x ∈ divisionSquareclassNorm.ker := by
  simp only [MonoidHom.mem_ker, divisionSquareclassNorm_commutes]

/-- The universal x-T value is sent to the same x-theta value used by the arithmetic proof. -/
theorem divisionAlgebraEquiv_x_sub_root (x : ℚ) :
    divisionAlgebraEquiv (algebraMap ℚ DivisionAlgebra x - AdjoinRoot.root
      (divisionCubic.map (algebraMap ℤ ℚ))) = algebraMap ℚ K x - theta := by
  rw [map_sub, AlgEquiv.commutes, divisionAlgebraEquiv_root]

theorem divisionSquareclass_x_sub_root (x : ℚ) (u : DivisionAlgebraˣ)
    (hu : (u : DivisionAlgebra) = algebraMap ℚ DivisionAlgebra x - AdjoinRoot.root
      (divisionCubic.map (algebraMap ℤ ℚ))) (hx : algebraMap ℚ K x - theta ≠ 0) :
    divisionSquareclassEquiv (QuotientGroup.mk u) =
      explicitClass (algebraMap ℚ K x - theta) hx := by
  apply congrArg QuotientGroup.mk
  apply Units.ext
  change divisionAlgebraEquiv (u : DivisionAlgebra) = algebraMap ℚ K x - theta
  rw [hu, divisionAlgebraEquiv_x_sub_root]

end CertifiedSelmer.Mathlib389.CubicField
