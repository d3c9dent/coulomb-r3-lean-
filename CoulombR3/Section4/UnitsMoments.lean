import CoulombR3.Section4.UnitsDomination
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open Quadratic Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {Q : ClassicalDensity S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}


lemma integral_domination (v : F.Valid P) (h : Clock b T S) (np : 0 < (n:ℝ))
    (hp : 0 < p) (e : Regular F n)
    (a : MemLp F.peak (ENNReal.ofReal p) (F.ensemble n)) :
    MemLp (frame F h).peak (ENNReal.ofReal p) ((frame F h).ensemble n) ∧
    (∫ y, ‖(frame F h).peak y‖^p ∂(frame F h).ensemble n) ≤
      (stretch b^2)^p * ∫ x, ‖F.peak x‖^p ∂F.ensemble n := by
  have m := array_law v h n
  have w := frame_valid (Q:=rescale P h) v h rfl
  have c := peak_meas w np (regular_frame v h e)
  have r := (Energy.lp_real (peak_meas v np e) hp).mp a
  have j := r.const_mul ((stretch b^2)^p)
  let g (y : State n) := ‖(frame F h).peak y‖^p
  have dom : ∀ᵐ x ∂F.ensemble n, ‖(g ∘ array b n) x‖ ≤ (stretch b^2)^p * ‖F.peak x‖^p := by
    filter_upwards [peak_norm v h e] with x hx
    simp only [Function.comp_apply, g]
    rw [Real.norm_of_nonneg (by positivity),
      ← Real.mul_rpow (sq_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx hp.le
  have mg : AEMeasurable g ((frame F h).ensemble n) := c.norm.pow_const p
  have i : Integrable (g ∘ array b n) (F.ensemble n) :=
    j.mono' (mg.comp_quasiMeasurePreserving m.quasiMeasurePreserving).aestronglyMeasurable dom
  refine ⟨(Energy.lp_real c hp).mpr ((m.integrable_comp_emb (array_embed h.pos n)).mp i),?_⟩
  rw [← m.integral_comp (array_embed h.pos n) g,← integral_const_mul]
  exact integral_mono_ae i j (dom.mono fun _ e => (le_abs_self _).trans e)

lemma power_limit (v : F.Valid P) (h : Clock b T S) (hp : 0 < p)
    (reg : ∀ {n : ℕ}, 0 < (n:ℝ) → Regular F n) (u : F.PowerLimit p) :
    (frame F h).PowerLimit p := by
  have a := u.1.and (eventually_gt_atTop (0:ℕ))
  have d := a.mono fun n e => integral_domination v h (by exact_mod_cast e.2) hp
    (reg (by exact_mod_cast e.2)) e.1
  have l := u.2.1.const_mul ((stretch b^2)^p)
  rw [mul_zero] at l
  have z : Tendsto (fun n => ∫ y, ‖(frame F h).peak y‖^p ∂(frame F h).ensemble n)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _) (d.mono fun _ e => e.2) l
  refine ⟨d.mono (fun _ e => e.1),z,?_⟩
  have e := ENNReal.tendsto_ofReal (Energy.zero_power z (show 0 < 1/p by positivity))
  rw [ENNReal.ofReal_zero] at e
  refine e.congr' ?_
  filter_upwards [d] with n i
  have m := i.1.aestronglyMeasurable.aemeasurable
  exact (Energy.lp_integral m hp ((Energy.lp_real m hp).mp i.1)).symm

theorem outcome (v : F.Valid P) (h : Clock b T S)
    (reg : ∀ {n : ℕ}, 0 < (n:ℝ) → Regular F n) (l : ε < η) (p : F.Outcome ε) :
    (frame F h).Outcome η :=
  ⟨rates v h l p,fun _ p1 p3 =>
    power_limit v h (zero_lt_one.trans_le p1) reg (p.moments _ p1 p3),
    fun k => fixed v h (p.fixed k)⟩

end
end CoulombR3.Section4.Units
