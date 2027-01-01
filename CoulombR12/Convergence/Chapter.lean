import CoulombR12.Convergence.Full

/-! R12, p:rates, p:limits and p:tv on one event. Here the control of
the true system includes all four bounds and the integrated force error.
We keep the same probability exponent and constant for all three statements,
including every positive sample size and every allowed marginal size. -/

open Set Function MeasureTheory
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section4.MeanField (power_mono tv_mono)
namespace CoulombR12.Rates
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 80000

open Returns Quadratic
variable {T a ε : ℝ}

structure Joint (B : IntervalBackground) (ε A l c C d : ℝ) : Prop where
  event : Energy.Success B (fun _ x =>
    OriginalControl B A l ε x ∧ Energy.Bounds B ε c C x) C d
  moments : ∀ p : ℝ, 1 ≤ p → p < 3 → Energy.Vanishes B (fun _ => Energy.peak B) p
  marginal : Marginal.TVRate B ε C d
  paths : ∀ k : ℕ, 1 ≤ k → Marginal.Fixed B k

/-- The data, time interval, weights and tolerance precede every constant.
The trial measure in `event` is the product law with density at time zero. -/
theorem joint_estimates (G : FlowData a T) (W : Weights)
    (hw : Hypotheses W G.toDensity) (ep : 0 < ε) (sm : ε < 1/12) :
    ∃ A l c C d : ℝ, 0 < A ∧ 0 < l ∧ 0 < c ∧ 0 < C ∧ 0 < d ∧
      Joint G.extended ε A l c C d := by
  obtain ⟨A,l,ap,lp,h⟩ := proposition_rates G W hw ep
  have u : High G.extended (fun _ => Good G.extended A l ε) :=
    h.mono (Filter.Eventually.of_forall fun _ _ v => v.toGood)
  have w := Energy.limits_high G ep sm ap u
  obtain ⟨⟨L,r,Lp,rp,tv⟩,paths⟩ := Marginal.from_rates G G.toDensity rfl ep sm u
  obtain ⟨Z,b,zp,bp,s⟩ := Energy.success (h.both w)
  let B := G.extended
  let C := max (max Z L) (upperConst B)
  have j : Z ≤ C := le_max_of_le_left (le_max_left ..)
  have k : L ≤ C := le_max_of_le_left (le_max_right ..)
  refine ⟨A,l,spacing B/2,C,min b r,ap,lp,half_pos (spacing_pos B),zp.trans_le j,
    lt_min bp rp,?_,fun _ p1 p3 => Energy.peak_vanishes G sm w p1 p3,
    tv_mono (F:=ofFlow G) tv Lp.le k (min_le_right ..) le_rfl,fun k _ => paths k⟩
  intro n np
  obtain ⟨E,m,q,u⟩ := s n np
  refine ⟨E,m,(sub_le_sub_left (power_mono np zp.le j (min_le_left ..)) _).trans q,?_⟩
  intro x hx
  exact ⟨(u x hx).1,(u x hx).2.weaken le_rfl (le_max_right ..)⟩

theorem proposition_rates_all_sizes (G : FlowData a T) (W : Weights)
    (hw : Hypotheses W G.toDensity) (ep : 0 < ε) (sm : ε < 1/12) :
    ∃ A l C d : ℝ, 0 < A ∧ 0 < l ∧ 0 < C ∧ 0 < d ∧
      Energy.Success G.extended (fun _ => OriginalControl G.extended A l ε) C d := by
  obtain ⟨A,l,_,C,d,ap,lp,_,cp,dp,s⟩ := joint_estimates G W hw ep sm
  refine ⟨A,l,C,d,ap,lp,cp,dp,?_⟩
  intro n np
  obtain ⟨E,m,t,u⟩ := s.event n np
  exact ⟨E,m,t,fun x hx => (u x hx).1⟩

theorem proposition_limits (G : FlowData a T) (W : Weights)
    (hw : Hypotheses W G.toDensity) (ep : 0 < ε) (sm : ε < 1/12) :
    (∃ c C d : ℝ, 0 < c ∧ 0 < C ∧ 0 < d ∧
      Energy.Success G.extended (fun _ => Energy.Bounds G.extended ε c C) C d) ∧
    ∀ p : ℝ, 1 ≤ p → p < 3 → Energy.Vanishes G.extended (fun _ => Energy.peak G.extended) p := by
  obtain ⟨_,_,c,C,d,_,_,sp,cp,dp,s⟩ := joint_estimates G W hw ep sm
  refine ⟨⟨c,C,d,sp,cp,dp,?_⟩,s.moments⟩
  intro n np
  obtain ⟨E,m,t,u⟩ := s.event n np
  exact ⟨E,m,t,fun x hx => (u x hx).2⟩

theorem proposition_tv (G : FlowData a T) (W : Weights)
    (hw : Hypotheses W G.toDensity) (ep : 0 < ε) (sm : ε < 1/12) :
    (∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ {n k : ℕ}, 0 < k → ∀ kn : k ≤ n,
      bulkSupOn (Marginal.distance G.extended kn) T ≤
        C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2))) ∧
    ∀ k : ℕ, 1 ≤ k → Marginal.Fixed G.extended k := by
  obtain ⟨_,_,_,C,d,_,_,_,cp,dp,s⟩ := joint_estimates G W hw ep sm
  exact ⟨⟨C,d,cp,dp,fun kp kn => Marginal.TVRate.supremum s.marginal kp kn⟩,s.paths⟩

end
end CoulombR12.Rates
