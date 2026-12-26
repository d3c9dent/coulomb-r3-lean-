import CoulombR3.Section2.TowerField
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

open Box
variable {R L T s d : ℝ} {g : ℝ → PhasePoint → ℝ}

theorem slide (h : Box R L T g) (hs : 0 ≤ s) (he : s+d ≤ T) :
    Box R L d (fun r => g (s+r)) := by
  have sub (r) (hr : r ∈ Icc 0 d) : s+r ∈ Icc 0 T :=
    ⟨add_nonneg hs hr.1,(add_le_add_right hr.2 s).trans he⟩
  refine ⟨⟨h.pos,?_,fun r hr => h.bd _ (sub r hr),fun r hr => h.supp _ (sub r hr)⟩,
    fun r hr => h.lip _ (sub r hr)⟩
  exact h.cont.comp (f := fun q : ℝ × PhasePoint => (s+q.1,q.2))
    (by fun_prop) (fun q hq => ⟨sub _ hq.1,trivial⟩)

theorem back_slide (h : Box R L T g) (hs : 0 ≤ s) (he : s+d ≤ T)
    {r : ℝ} (hr : r ∈ Icc 0 d) (z : PhasePoint) :
    h.back (s+r) z = h.back s ((slide h hs he).back r z) := by
  have sub (t) (ht : t ∈ Icc 0 d) : s+t ∈ Icc 0 T :=
    ⟨add_nonneg hs ht.1,(add_le_add_right ht.2 s).trans he⟩
  have ho : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl,hr.1.trans hr.2⟩
  have hh : s ∈ Icc 0 T := by simpa using sub 0 ho
  let U := h.flow (sub r hr)
  let H := slide h hs he
  let V : RoughIntegralFlow 0 d r (vector (fun t => g (s+t))) :=
    ⟨fun w t => U.atPhase w (s+t), fun w =>
      (U.continuousOn w).comp (continuousOn_const.add continuousOn_id) sub,by
      intro w t ht
      change U.atPhase w (s+t) = w + ∫ u in r..t, vector g (s+u) (U.atPhase w (s+u))
      rw [intervalIntegral.integral_comp_add_left (fun v => vector g v (U.atPhase w v)) s]
      exact U.equation w _ (sub t ht)⟩
  have hv := V.restart (H.flow hr) hr hr (kp R L).le H.vi H.vlip z ho
  rw [V.initial hr] at hv
  change (H.flow hr).atPhase z 0 = U.atPhase z (s+0) at hv
  rw [add_zero] at hv
  rw [h.back_eq (sub r hr),h.back_eq hh,H.back_eq hr,hv]
  exact (U.restart (h.flow hh) (sub r hr) hh (kp R L).le h.vi h.vlip z
    (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hs.trans hh.2⟩)).symm
end
end CoulombR3.Section2.Background.Picard.Tower
