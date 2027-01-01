import CoulombR12.Slices.Charts

/-! Transfer to small defects near the limiting zero set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Slices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r p K c d : ℝ} {x y : E} {A : U →L[ℝ] E} {H D : Set E}
open Shooting

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {S : Type} [MetricSpace S] {f : S × E → R3} {n : ℕ}
    {Q : Set S} {L M : Set (S × E)}

lemma near {X : Type*} [TopologicalSpace X] {A W : Set X} {g : X → ℝ}
    (c : IsCompact A) (o : IsOpen W) (h : ContinuousOn g A)
    (s : ∀ x ∈ A, g x ≤ 0 → x ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, g x ≤ δ → x ∈ W := by
  by_cases t : (A \ W).Nonempty
  · obtain ⟨x,hx,m⟩ := (c.diff o).exists_isMinOn t (h.mono sdiff_subset)
    have p := lt_of_not_ge (fun u => hx.2 (s x hx.1 u))
    refine ⟨g x/2,half_pos p,fun y hy k => Classical.byContradiction fun e => ?_⟩
    exact (not_le_of_gt (half_lt_self p)) ((m (show y ∈ A \ W from ⟨hy,e⟩)).trans k)
  exact ⟨1,one_pos,fun x hx _ => Classical.byContradiction fun e => t ⟨x,hx,e⟩⟩

/-- A continuous scalar defect can encode separation, eligibility and target error.
The rank test is imposed only at zero defect. -/
theorem near_charts {J : S × E → E →L[ℝ] R3} {g : S × E → ℝ}
    (co : Convex ℝ D) (c : IsCompact M) (cg : Continuous g)
    (dif : ∀ s ∈ Q, ∀ y ∈ D, HasFDerivWithinAt (fun y => f (s,y)) (J (s,y)) D y)
    (cts : Continuous J)
    (rk : ∀ a ∈ M, g a ≤ 0 → n ≤ rank (J a)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ s ∈ Q, ∀ p r : ℝ, 0 ≤ p → 0 ≤ r →
    ∀ (x : E) (H : Set E), MeasurableSet H → H ⊆ closedBall x r →
      (∀ y ∈ H, y ∈ D ∧ (s,y) ∈ M ∧ g (s,y) ≤ δ ∧ ‖f (s,y)‖ ≤ p) →
      r^n * volume.real H ≤ C * r ^ Module.finrank ℝ E * p^n := by
  obtain ⟨G,u,j,C,a,h⟩ := charts co (c.inter_right (isClosed_le cg continuous_const))
    dif (fun _ _ => cts.continuousWithinAt)
    (fun x hx => rk x hx.1 hx.2)
  obtain ⟨δ,b,k⟩ := near c u cg.continuousOn (fun x hx t => j ⟨hx,t⟩)
  refine ⟨δ,C,b,a,?_⟩
  intro s hs p r hp hr x H hm sub t
  apply h s hs p r hp hr x H hm sub
  intro y hy
  obtain ⟨i,l,m,v⟩ := t y hy
  exact ⟨i,k _ l m,v⟩

theorem compact_volume {J : S × E → E →L[ℝ] R3} {g : S × E → ℝ}
    (co : Convex ℝ D) (c : IsCompact M) (cg : Continuous g)
    (dif : ∀ s ∈ Q, ∀ y ∈ D, HasFDerivWithinAt (fun y => f (s,y)) (J (s,y)) D y)
    (cts : Continuous J)
    (rk : ∀ a ∈ M, g a ≤ 0 → n ≤ rank (J a)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ s ∈ Q, ∀ p : ℝ, 0 ≤ p →
    ∀ H : Set E, MeasurableSet H →
      (∀ y ∈ H, y ∈ D ∧ (s,y) ∈ M ∧ g (s,y) ≤ δ ∧ ‖f (s,y)‖ ≤ p) →
      volume.real H ≤ C * p^n := by
  obtain ⟨δ,C,b,a,h⟩ := near_charts co c cg dif cts rk
  obtain ⟨r,hr,e⟩ := ((c.image (continuous_snd : Continuous (@Prod.snd S E))).isBounded.subset_closedBall_lt 0 (0:E))
  refine ⟨δ,C*r^(Module.finrank ℝ E)/r^n,b,by positivity,?_⟩
  intro s hs p hp H hm t
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
  exact h s hs p r hp hr.le 0 H hm (fun y hy => e ⟨(s,y),(t y hy).2.1,rfl⟩) t

end
end CoulombR12.Slices
