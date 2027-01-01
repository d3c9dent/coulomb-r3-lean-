import CoulombR12.GapDetails.Tests

/-! The literal maximum-minus-minimum domain is measurable and equals the two gap conditions, including equality at either boundary. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.GapDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleTrace CycleBox Returns
open CycleIntegral (orbits)
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j k : V}
    {a T C R D d h r u l b : ℝ} {K : Set PhasePoint}
    {F : FlowData a T} {Z : V → Motion} {p q J t : V → ℝ} {G : Set (V → ℝ)}
    {z : V → PhasePoint}

def span [Nonempty V] (t : V → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty t - Finset.univ.inf' Finset.univ_nonempty t

theorem extreme [Nonempty V] (t : V → ℝ) :
    IsGreatest (range fun x : V × V => |t x.1-t x.2|) (span t) := by
  have le (i j : V) : t i-t j ≤ span t :=
    sub_le_sub (Finset.le_sup' t (Finset.mem_univ i))
      (Finset.inf'_le t (Finset.mem_univ j))
  constructor
  · obtain ⟨i,_,a⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty t
    obtain ⟨j,_,b⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t
    have h := le i i
    rw [sub_self] at h
    exact ⟨(i,j),by dsimp only;unfold span at *;rw [a,b] at h ⊢;exact abs_of_nonneg h⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact abs_sub_le_iff.mpr ⟨le i j,le j i⟩

def dates [Nonempty V] (a T C D : ℝ) :=
  {t : V → ℝ | (∀ i, t i ∈ Icc (-a) T) ∧ span t ∈ Icc D (C*D)}

theorem membership [Nonempty V] :
    t ∈ dates a T C D ↔ (∀ i, t i ∈ Icc (-a) T) ∧
      (∃ i j, D ≤ |t i-t j|) ∧ ∀ i j, |t i-t j| ≤ C*D := by
  obtain ⟨⟨⟨x,y⟩,eq⟩,m⟩ := extreme t
  have e : |t x-t y| = span t := eq
  have bound (i j : V) : |t i-t j| ≤ span t := m ⟨(i,j),rfl⟩
  constructor
  · rintro ⟨l,h,u⟩
    exact ⟨l,⟨x,y,h.trans_eq e.symm⟩,fun i j => (bound i j).trans u⟩
  rintro ⟨l,⟨i,j,d⟩,u⟩
  exact ⟨l,d.trans (bound i j),e.symm.trans_le (u x y)⟩

theorem measurable [Nonempty V] : MeasurableSet (dates (V:=V) a T C D) := by
  have e : dates (V:=V) a T C D = {t : V → ℝ | (∀ i, t i ∈ Icc (-a) T) ∧
      (∃ i j, D ≤ |t i-t j|) ∧ ∀ i j, |t i-t j| ≤ C*D} :=
    Set.ext fun _ => membership
  rw [e]
  simp only [ofPred_and,ofPred_forall,ofPred_exists]
  exact (MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Icc)).inter
    ((MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      measurableSet_le measurable_const ((measurable_pi_apply i).sub (measurable_pi_apply j)).abs).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply i).sub (measurable_pi_apply j)).abs measurable_const))

end
end CoulombR12.GapDetails
