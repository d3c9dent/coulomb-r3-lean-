import CoulombR12.Returns.Chain

/-! The two-position density estimate for any bounded phase density at
any initial time. Negative measuring times use exactly the free extension. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Local
variable {a b s t u T c C : ℝ} {F : PhasePoint → PhasePoint} {μ : Measure PhasePoint}
    {g : R3 × R3 → ℝ≥0∞}

theorem phase_volume (hc : 0 < c) (hf : Measurable F)
    (hx : ∀ x v w : R3, c * ‖v-w‖ ≤ ‖(F (x,v)).1 - (F (x,w)).1‖) (hg : Measurable g) :
    (∫⁻ z : PhasePoint, g (z.1,(F z).1)) ≤
      ENNReal.ofReal (c⁻¹ ^ 3) * ∫⁻ x : R3, ∫⁻ y : R3, g (x,y) := by
  have m : Measurable (fun z : PhasePoint => g (z.1,(F z).1)) :=
    hg.comp (measurable_fst.prodMk hf.fst)
  rw [Measure.volume_eq_prod,lintegral_prod _ m.aemeasurable,
    ←lintegral_const_mul _ hg.lintegral_prod_right']
  apply lintegral_mono
  intro x
  have h : Measurable (fun v : R3 => (F (x,v)).1) :=
    hf.fst.comp (measurable_const.prodMk measurable_id)
  exact lintegral_comp_le_of_expanding hc h (hx x) (hg.comp (measurable_const.prodMk measurable_id))

theorem transported_bound (hμ : μ ≤ ENNReal.ofReal C • volume)
    {S : PhasePoint → PhasePoint} (hS : MeasurePreserving S volume volume) :
    μ.map S ≤ ENNReal.ofReal C • volume := by
  have m := Measure.map_mono hμ hS.measurable
  rwa [Measure.map_smul _ hS.measurable.aemeasurable,hS.map_eq] at m

theorem two_positions (hμ : μ ≤ ENNReal.ofReal C • volume) (hC : 0 ≤ C)
    {S : PhasePoint → PhasePoint} (hS : MeasurePreserving S volume volume)
    (hc : 0 < c) (hf : Measurable F)
    (hx : ∀ x v w : R3, c * ‖v-w‖ ≤ ‖(F (x,v)).1 - (F (x,w)).1‖) (hg : Measurable g) :
    (∫⁻ z : PhasePoint, g ((S z).1,(F (S z)).1) ∂μ) ≤
      ENNReal.ofReal (C * c⁻¹ ^ 3) * ∫⁻ x : R3, ∫⁻ y : R3, g (x,y) := by
  have m : Measurable (fun z : PhasePoint => g (z.1,(F z).1)) :=
    hg.comp (measurable_fst.prodMk hf.fst)
  rw [←lintegral_map m hS.measurable,ENNReal.ofReal_mul hC,mul_assoc]
  refine le_trans (lintegral_mono' (transported_bound hμ hS) le_rfl) ?_
  rw [lintegral_smul_measure,smul_eq_mul]
  exact mul_le_mul_right (phase_volume hc hf hx hg) _

theorem finite_density {f : PhasePoint → ℝ} (hb : ∀ z, f z ≤ C) :
    phaseDensity f ≤ ENNReal.ofReal C • volume := by
  rw [phaseDensity,←withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (hb z))

theorem canonical_sym (P : Density T) (s : ℝ) (x v w : R3) :
    ⟪(Window.canonical P).spatial s x v,w⟫ = ⟪v,(Window.canonical P).spatial s x w⟫ := by
  by_cases h : s ∈ Icc 0 T
  · simpa [Window.canonical,RoughFieldData.extend,h] using P.sym s h x v w
  · simp [Window.canonical,RoughFieldData.extend,h]

/-- The formula includes arbitrary common forcing and arbitrary bounded
phase density, on the whole extended interval. Only the lag must be short. -/
theorem two_time_lintegral_le (P : Density T) (hu : u ∈ Icc a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (ne : t ≠ s)
    (short : |t-s| ≤ localTime P.M) {force : ℝ → R3} (i : IntegrableOn force (Icc a b))
    (hμ : μ ≤ ENNReal.ofReal C • volume) (hC : 0 ≤ C) (hg : Measurable g) :
    let S := ((Window.canonical P).flow hu i).atPhase
    (∫⁻ z : PhasePoint, g ((S z s).1,(S z t).1) ∂μ) ≤
      ENNReal.ofReal (C * ((14/15:ℝ) * |t-s|)⁻¹ ^ 3) * ∫⁻ x : R3, ∫⁻ y : R3, g (x,y) := by
  let B := Window.canonical P
  let U := (B.flow hu i).atPhase
  let S (z : PhasePoint) := U z s
  let F (z : PhasePoint) := (B.flow hs i).atPhase z t
  have hS : MeasurePreserving S volume volume :=
    B.flow_measurePreserving hu hs i (fun r _ => canonical_sym P r)
  have e (z : PhasePoint) : F (S z) = U z t := B.flow_restart hu hs ht i z
  have m := two_positions hμ hC hS
    (mul_pos (by norm_num : (0:ℝ) < 14/15) (abs_pos.mpr (sub_ne_zero.mpr ne)))
    (show Measurable F from B.flow_measurable hs ht i)
    (flow_expansion B i hs ht short) hg
  simp_rw [e] at m
  exact m

theorem law_two_positions (P : Density T) (hu : u ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (ne : t ≠ s) (short : |t-s| ≤ localTime P.M)
    (hg : Measurable g) :
    (∫⁻ z : PhasePoint, g ((P.move u s z).1,(P.move u t z).1) ∂phaseDensity (P.f u)) ≤
      ENNReal.ofReal (P.cf * ((14/15:ℝ) * |t-s|)⁻¹ ^ 3) * ∫⁻ x : R3, ∫⁻ y : R3, g (x,y) := by
  simp_rw [P.move_eq hu hs,P.move_eq hu ht]
  exact two_time_lintegral_le P hu hs ht ne short (force:=fun _ => 0) integrableOn_zero
    (finite_density (P.bounded _ hu)) P.hcf.le hg

end Local
end
end CoulombR12
