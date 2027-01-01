import CoulombR12.CycleLong.Reflect

/-! Joint long-gap integral is bounded by the volume of a two-flight record. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLong
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}

lemma transport (F : FlowData a T) (v : Range F.toDensity H K R)
    (m : MeasurableSet K) (a₀ : a ≤ d/4) (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u) :
    (∫⁻ t in far a T d p q r u, energy K (orbit F.toDensity H) p q r u t) ≤
      top p q * top r u * (4 * volume (mark F.toDensity H K R d p r)) := by
  let E := mark F.toDensity H K R d p r
  have e : MeasurableSet E := record_meas F.toDensity H H m _ _ _ _
  have sub : far a T d p q r u ⊆ dates a T := fun _ h => h.1
  have x := fold_sections F.haT e (Measure.restrict_mono sub le_rfl)
  have b : top p q * top r u ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (cp (by positivity) (by positivity))))
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (cp (by positivity) (by positivity))))
  refine le_trans ?_ (mul_le_mul' le_rfl x)
  rw [← lintegral_const_mul' _ _ b]
  refine lintegral_mono_ae ((ae_restrict_mem far_m).mono fun t ht => ?_)
  exact CycleBox.support pp qp rp up
    (e.preimage (show Measurable (fun z : Twin => (z,fold t)) by fun_prop))
    (fun _ => report F v a₀ pp qp rp up ht)

lemma range (P : Density T) (D : ℝ) :
    ∃ R, 0 < R ∧ ∀ H : Force T, H.cost ≤ 1 → ∀ K ⊆ closedBall (0:PhasePoint) D, Range P H K R := by
  obtain ⟨R,l,h⟩ := Returns.Chart.reference_range P D
  have gp := growth_pos P
  refine ⟨R+growth P,add_pos l gp,?_⟩
  intro H k K sub z m t ht
  have a := h t ht _ (mem_closedBall_zero_iff.mp (sub m))
  have u := H.stability P (left_mem_Icc.mpr (ht.1.trans ht.2)) ht z
  rw [dist_eq_norm] at u
  have w := u.trans (mul_le_of_le_one_left gp.le k)
  exact (norm_le_norm_sub_add _ (P.move 0 t z)).trans_lt
    (by rw [add_comm];exact add_lt_add_of_lt_of_le a w)

end
end CoulombR12.CycleLong
