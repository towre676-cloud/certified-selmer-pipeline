module

public import Local389

/-! Conditional endgame for the genuine cohomological Tate–Shafarevich group.
Surjectivity of the global Kummer map onto Selmer is still a hypothesis here;
it is not asserted by this module. No finiteness hypothesis on Sha is used. -/

@[expose] public section
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
namespace CertifiedSelmer.Cohomology389

variable {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra ℚ (L i)]
  (tau : (i : ι) → SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (L i))

/-- Once the global Kummer image fills Selmer, the actual cohomological Sha[2] is zero. -/
theorem sha_two_subsingleton_of_kummer_surjective
    (h : Function.Surjective (W.kummerSelmerMap tau hTwo)) :
    Subsingleton (AddSubgroup.torsionBy (W.shafarevichTateGroup tau) 2) := by
  have hz (z : AddSubgroup.torsionBy (W.shafarevichTateGroup tau) 2) : z = 0 := by
    obtain ⟨c, rfl⟩ := W.selmerShaMap_surjective tau hTwo z
    exact (W.exact_kummerSelmerMap_selmerShaMap tau hTwo c).mpr (h c)
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

/-- Conditional vanishing of every element of 2-power order in actual cohomological Sha.
The substantive surjectivity hypothesis remains to be supplied by the explicit descent. -/
theorem sha_two_power_eq_zero_of_kummer_surjective
    (h : Function.Surjective (W.kummerSelmerMap tau hTwo))
    (n : ℕ) (x : W.shafarevichTateGroup tau) (hx : (2 ^ n) • x = 0) : x = 0 := by
  letI := sha_two_subsingleton_of_kummer_surjective tau h
  have htwo (y : W.shafarevichTateGroup tau) (hy : 2 • y = 0) : y = 0 := by
    let t : AddSubgroup.torsionBy (W.shafarevichTateGroup tau) 2 :=
      ⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr hy⟩
    exact congrArg Subtype.val (Subsingleton.elim t 0)
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    apply ih x
    apply htwo ((2 ^ n) • x)
    simpa only [pow_succ, mul_nsmul] using hx

end CertifiedSelmer.Cohomology389
end
