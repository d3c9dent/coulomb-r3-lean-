import CoulombR12.Statement.Singleton

/-! The complete conclusion, including Lᵖ convergence, on [0,0]. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Statement
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Background Picard Returns
open scoped Interval RealInnerProductSpace
variable {T R d k r : ℝ}

open Particles
open CoulombR3.Section4.Main (RatesOn OnEvent SolvesA meanSquare energyErrors W₂ variation
  iid motion marginalLaw MomentLimit PathLimit peakLoss reference coupled uniformError pathDistance
  probability_of_mass forward)
variable {n j : ℕ} {f₀ : PhasePoint → ℝ} {f g : ℝ → PhasePoint → ℝ}
    {Φ Ψ : ℝ → PhasePoint → PhasePoint} {ε p : ℝ}

/-- The singleton interval has the same integrable majorant as any
positive classical window starting at these data. -/
theorem zero_moments {a : ℝ} (G : FlowData a T) (eg : G.f 0 = f₀)
    (ef : f 0 = f₀) (pp : 0 < p) (h : MomentLimit f₀ G.f T p) :
    MomentLimit f₀ f 0 p := by
  have dom (n : ℕ) (np : 0 < n) : ∀ᵐ x ∂iid f₀ n, ‖peakLoss f 0 x‖ ≤ ‖peakLoss G.f T x‖ := by
    filter_upwards [h.bounded n np] with x hx
    have e : peakLoss f 0 x = W₂ G.f x 0 ^ 2 + energyErrors G.f x 0 := by
      simp only [peak_zero,W₂,energyErrors,ef,eg]
    rw [Real.norm_of_nonneg (show 0 ≤ peakLoss f 0 x from by
      rw [peak_zero,energyErrors]; positivity),e]
    exact (le_csSup hx ⟨0,G.origin,rfl⟩).trans (le_abs_self _)
  have mem (n : ℕ) (np : 0 < n) : MemLp (peakLoss f 0) (ENNReal.ofReal p) (iid f₀ n) :=
    (h.member n np).mono (peak_zero_meas G eg ef np).aestronglyMeasurable (dom n np)
  refine ⟨?_,mem,?_,?_⟩
  · intro n np
    exact Eventually.of_forall fun x => by simp
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.integral
    · exact Eventually.of_forall fun n => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    have a := mem n np
    have b := h.member n np
    apply integral_mono_ae
      ((CoulombR3.Section4.Energy.lp_real a.aestronglyMeasurable.aemeasurable pp).mp a)
      ((CoulombR3.Section4.Energy.lp_real b.aestronglyMeasurable.aemeasurable pp).mp b)
    exact (dom n np).mono fun _ d => Real.rpow_le_rpow (norm_nonneg _) d pp.le
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.norm
  · exact Eventually.of_forall fun _ => bot_le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  exact eLpNorm_mono_ae (mem n np).aestronglyMeasurable (dom n np)

theorem singleton (I : C11.Datum) (Q : Tower.First 0) (ef : Q.f 0 = I.p)
    (hc : Continuous (uncurry (coupledFlow Q))) :
    (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn I.p Q.f (coupledFlow Q) 0 ε) ∧
    (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit I.p Q.f 0 p) ∧
    (∀ j : ℕ, 1 ≤ j → PathLimit I.p hc 0 j) := by
  obtain ⟨pos,cap,P,e,_⟩ := Window.lemma_1_2_window I
  let G : FlowData (Window.T₀ I) (Window.T₀ I) := ⟨P,pos,le_rfl,by linarith⟩
  have bud : (∫ t in Icc 0 (Window.T₀ I), (t+Window.T₀ I) * G.D₀ t) ≤ 1/16 :=
    (Window.shifted_cap P pos.le e le_rfl).trans (by norm_num)
  have h (ε : ℝ) (ep : 0 < ε) (es : ε < 1/12) :
      Conclusions (Φ:=G.Φ) I.p P.f G.joint (Window.T₀ I) ε :=
    from_trajectory_estimate G e ep es (Rates.small G ep bud) fun _ _ => rfl
  have st (z : PhasePoint) : coupledFlow Q 0 z = z := by
    rw [coupled_eq Q (left_mem_Icc.mpr le_rfl),phase_start Q le_rfl]
  exact ⟨fun ε ep es => zero_rates I.prob ef e st pos.le (h ε ep es).rates,
    fun p p1 p3 => zero_moments G e ef (zero_lt_one.trans_le p1)
      ((h (1/24) (by norm_num) (by norm_num)).moments p p1 p3),
    fun j _ => zero_paths I.prob hc st j⟩

end
end CoulombR12.Statement
