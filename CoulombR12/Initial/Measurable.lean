import CoulombR12.Initial.Forecast

/-! The variable speed scale need only be Borel. Keeping the radius
as an independent coordinate gives a closed projection before composing. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
abbrev Request := Pair × ℝ

def two (F : FlowData a T) := {z : Request |
    ∃ s t : ℝ, s ∈ Icc 0 T ∧ t ∈ Icc 0 T ∧
      ‖(F.Φ s z.1.1).1 - (F.Φ s z.1.2).1‖ ≤ z.2 ∧
      ‖(F.Φ t z.1.1).1 - (F.Φ t z.1.2).1‖ ≤ z.2 ∧ lag F ≤ |s-t|}

theorem two_closed (F : FlowData a T) : IsClosed (two F) := by
  let X := Request × (ℝ × ℝ)
  let A (p : X) (t : ℝ) := ‖(F.Φ t p.1.1.1).1 - (F.Φ t p.1.1.2).1‖
  have c (t : X → ℝ) (ct : Continuous t) : Continuous (fun p => A p (t p)) :=
    ((F.joint.comp (ct.prodMk continuous_fst.fst.fst)).fst.sub
      (F.joint.comp (ct.prodMk continuous_fst.fst.snd)).fst).norm
  let U := {p : X | A p p.2.1 ≤ p.1.2 ∧ A p p.2.2 ≤ p.1.2 ∧ lag F ≤ |p.2.1-p.2.2|}
  have m : IsClosed U := (isClosed_le (c _ continuous_snd.fst) continuous_fst.snd).inter
    ((isClosed_le (c _ continuous_snd.snd) continuous_fst.snd).inter
      (isClosed_le continuous_const (continuous_snd.fst.sub continuous_snd.snd).abs))
  have e : two F = {x | ∃ y ∈ Icc 0 T ×ˢ Icc 0 T, (x,y) ∈ U} := by
    ext x
    exact ⟨fun ⟨s,t,p,q,g⟩ => ⟨(s,t),⟨p,q⟩,g⟩,
      fun ⟨y,⟨p,q⟩,g⟩ => ⟨y.1,y.2,p,q,g⟩⟩
  rw [e]
  exact Exceptional.project (isCompact_Icc.prod isCompact_Icc) m

theorem speed_meas (N : ℝ) : Measurable (fun z : Pair => speed N z.1 z.2) := by
  unfold speed gap; fun_prop

theorem gap_meas : Measurable (fun z : Pair => gap z.1 z.2) := by unfold gap; fun_prop

theorem slow_meas (N q : ℝ) : MeasurableSet (slow N q) :=
  measurableSet_le (speed_meas N) measurable_const

theorem marked_meas (F : FlowData a T) (N ψ : ℝ) :
    MeasurableSet {z : Pair | mark (background F) N ψ z.1 z.2} := by
  let Ω := fun z : Pair => (z,wide N ψ (speed N z.1 z.2))
  have v : Measurable Ω := by unfold Ω wide Passages.radius speed gap; fun_prop
  have e : {z : Pair | mark (background F) N ψ z.1 z.2} =
      slow N (cutoff N ψ) ∪ ({z : Pair | cutoff N ψ < speed N z.1 z.2} ∩
        {z : Pair | speed N z.1 z.2 / 2 ≤ gap z.1 z.2} ∩ Ω ⁻¹' two F) := by
    ext z
    constructor
    · rintro (h|⟨l,g,t,s,⟨t₁,t₂⟩,⟨s₁,s₂⟩,d⟩)
      · exact Or.inl h
      exact Or.inr ⟨⟨l,g⟩,t,s,t₁,s₁,t₂,s₂,d⟩
    · rintro (h|⟨⟨l,g⟩,t,s,t₁,s₁,t₂,s₂,d⟩)
      · exact Or.inl h
      exact Or.inr ⟨l,g,t,s,⟨t₁,t₂⟩,⟨s₁,s₂⟩,d⟩
  rw [e]
  exact (slow_meas ..).union (((measurableSet_lt measurable_const (speed_meas N)).inter
    (measurableSet_le ((speed_meas N).div_const _) gap_meas)).inter (v (two_closed F).measurableSet))

theorem forecast_meas (F : FlowData a T) (N ψ : ℝ) (k : MeasurableSet K) :
    MeasurableSet (forecast F N ψ K) :=
  (measurable_fst k).inter ((measurable_snd k).inter
    ((measurableSet_lt measurable_const (speed_meas N)).inter (marked_meas F N ψ)))

end
end CoulombR12.Initial
