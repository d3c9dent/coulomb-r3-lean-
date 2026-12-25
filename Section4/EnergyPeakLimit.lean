import CoulombR3.Section4.EnergyVanishing
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


open TreeVolume

lemma dominated_initial (B : ExtendedBackground) {f : State n → ℝ} [NeZero n]
    (m : AEMeasurable f (samples B (Fin n))) (cp : 0 ≤ C) (p1 : 1 ≤ p) (p3 : p < 3)
    (b : ∀ᵐ x ∂samples B (Fin n), ‖f x‖ ≤ C*initial x) :
    Integrable (fun x => ‖f x‖ ^ p) (samples B (Fin n)) ∧
    (∫ x, ‖f x‖ ^ p ∂samples B (Fin n)) ≤ C^p * initialCap B p := by
  have h := initial_moment B p1 p3 n
  have d : ∀ᵐ x ∂samples B (Fin n), ‖f x‖ ^ p ≤ C^p * initial x ^ p := by
    filter_upwards [b] with x hx
    rw [←Real.mul_rpow cp (zero_le_one.trans (initial_one x))]
    exact Real.rpow_le_rpow (norm_nonneg _) hx (zero_le_one.trans p1)
  have j := h.1.const_mul (C^p)
  have i : Integrable (fun x => ‖f x‖^p) (samples B (Fin n)) :=
    j.mono' (m.norm.pow_const p).aestronglyMeasurable (d.mono fun x hx =>
      (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).le.trans hx)
  refine ⟨i,(integral_mono_ae i j d).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

def Limits (B : ExtendedBackground) (ε : ℝ) (x : State n) :=
  rates B x ∧ ∀ t ∈ Icc 0 B.T, errors B x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε)

def threshold (B : ExtendedBackground) (ε : ℝ) (n : ℕ) :=
  (upperConst B * (n:ℝ)^(-(1/6:ℝ)))^2 + (n:ℝ)^(-(1/2:ℝ)+ε)

lemma threshold_small (B : ExtendedBackground) (small : ε < 1/12) :
    Tendsto (threshold B ε) atTop (𝓝 0) := by
  have h := ((decay_power (show -(1/6:ℝ) < 0 by norm_num)).const_mul (upperConst B)).pow 2
  have k := h.add (decay_power (show -(1/2:ℝ)+ε < 0 by linarith))
  rw [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at k
  exact k

lemma peak_small (h : Limits B ε x) : peak B x ≤ threshold B ε n := by
  apply sup_le B.hT.le
  intro t ht
  exact add_le_add (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.1 t ht).2 2) (h.2 t ht)

theorem peak_vanishes (G : Background.Solution a T) (small : ε < 1/12)
    (h : High G.extended (fun _ => Limits G.extended ε)) (p1 : 1 ≤ p) (p3 : p < 3) :
    Vanishes G.extended (fun _ => peak G.extended) p := by
  obtain ⟨b,pb,b3⟩ := exists_between p3
  let B := G.extended
  apply from_moment (C:=coeff B ^ b * initialCap B b) (zero_lt_one.trans_le p1) pb h
    (threshold_small B small) (fun n => by unfold threshold;positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  let : NeZero n := ⟨np.ne'⟩
  have g := peak_cap G n
  have i := dominated_initial B (peak_meas G n) (coeff_pos B).le (p1.trans pb.le) b3
    (g.mono fun _ e => (Real.norm_of_nonneg e.1).le.trans e.2)
  exact ⟨peak_meas G n,i.1,i.2,g.mono fun x e l => (Real.norm_of_nonneg e.1).le.trans
    (peak_small l)⟩

end
end CoulombR3.Section4.Energy
