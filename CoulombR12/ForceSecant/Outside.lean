import CoulombR12.ForceDetails.Card

/-! Geometric and two-edge consequences of being outside the smaller R12 set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceSecant
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}

theorem outside (p : IsPhysicalSystem B S ω s P)
    (adm : IsBulkAdmissible (bulkStrongGraph P B.T A β) (bulkK0 β) i U)
    (out : j ∉ aside P B.T A β i U f H) :
    j ∉ H ∧ j ∉ U ∧ j ≠ i ∧
    ((n:ℝ)^β < bulkWeight P B.T A j (f j) → f j ≠ i ∧
      bulkWeight P B.T A i j * bulkWeight P B.T A j (f j) < probeLog n ^ (-4:ℝ)) := by
  have pn := p.2.2.2.2.1
  have h : j ∉ H := fun h => out (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have m : j ∉ U ∪ ({i} : Finset (Fin n)) :=
    fun h => out (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have a : j ∉ U := fun h => m (Finset.mem_union_left _ h)
  have e : j ≠ i := fun c => m (Finset.mem_union_right _ (Finset.mem_singleton.mpr c))
  refine ⟨h,a,e,fun z => ?_⟩
  have ne : f j ≠ i := by
    intro l
    refine a (adm.2.1 j ⟨e.symm,?_⟩)
    rw [pn,bulkWeight_symm P B.T A i j,←l]
    exact z
  refine ⟨ne,lt_of_not_ge fun le => out (Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ j,e,by rwa [pn],ne,le⟩))⟩

theorem nonhit (rp : 0 < R)
    (out : j ∉ probeHits (P.x i) (P.v i) (fun j t => S.Y j t ω)
      (fun j t => S.U j t ω) R J) (ht : t ∈ J) :
    10*R ≤ 10*probeD R (P.v i) (fun u => S.U j u ω) t ∧
      10*probeD R (P.v i) (fun u => S.U j u ω) t < ‖P.x i t - S.Y j t ω‖ ∧
      probeD R (P.v i) (fun u => S.U j u ω) t ≤ ‖P.x i t - S.Y j t ω‖ := by
  have d := le_probeD rp (P.v i) (fun u => S.U j u ω) t
  have h : 10*probeD R (P.v i) (fun u => S.U j u ω) t < ‖P.x i t - S.Y j t ω‖ :=
    lt_of_not_ge fun x => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,x⟩)
  exact ⟨by linarith,h,by linarith⟩

end
end CoulombR12.ForceSecant
