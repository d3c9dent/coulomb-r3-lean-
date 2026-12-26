import CoulombR3.Section2.TowerShift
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
variable {R L T : ℝ}

theorem velocity (n : ℕ) (R C : ℝ) (hc : 0 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {L D T : ℝ} {g : ℝ → PhasePoint → ℝ},
      Box R L T g → L ≤ C → 1 ≤ D → (∀ t ∈ Icc 0 T, J n D C (g t)) →
      ∀ t ∈ Icc 0 T, J n D M (vector g t) := by
  obtain ⟨H,hH,hb⟩ := field_bound n scalarK R
  let A := (inl ℝ R3 R3).comp (snd ℝ R3 R3)
  let B := fst ℝ R3 R3
  let E := inr ℝ R3 R3
  refine ⟨max 1 (‖A‖ + cost n (cost n ‖B‖ * (H*C)) * ‖E‖),le_max_left ..,?_⟩
  intro L D T g h hl hd hj t ht
  have hn := zero_le_one.trans hd
  have hf : J n D (H*C) (selfField g t) := by
    rw [selfField_eq]
    exact hb (Scaled.raiseC h.toCompactJet hl) hd hj t ht
  have e : vector g t = ⇑A + (⇑E ∘ selfField g t ∘ ⇑B) := by
    funext z
    simp [vector,A,B,E]
  rw [e]
  exact ((linear A le_rfl hn).add (((linear B le_rfl hn).compose hf hn
    (mul_nonneg (zero_le_one.trans hH) hc)).compose (linear E le_rfl hn) hn
      (norm_nonneg E))).mono (le_max_right ..) hn

theorem J.scale {f : X → Y} (h : J n D C f) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {E : ℝ} (he : D ≤ E) : J n E C f := by
  induction n generalizing Y C with
  | zero => exact base.mpr h.lip
  | succ n ih =>
    obtain ⟨a,b,c⟩ := succ.mp h
    exact succ.mpr ⟨a,b,(ih c (mul_nonneg hc hd)).mono
      (mul_le_mul_of_nonneg_left he hc) (hd.trans he)⟩

theorem reset {f : X → Y} (h : J n D C f) (hc : 1 ≤ C) (hd : 1 ≤ D)
    (hl : 1 ≤ L) (lip : ∀ x y, ‖f x-f y‖ ≤ L*‖x-y‖) : J n (C*D) L f := by
  cases n with
  | zero => exact base.mpr lip
  | succ n =>
    have hn := zero_le_one.trans hd
    have hp := zero_le_one.trans hc
    obtain ⟨a,_,c⟩ := succ.mp h
    have hL := zero_le_one.trans hl
    have hf : LipschitzWith ⟨L,hL⟩ f := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]; exact lip x y
    exact succ.mpr ⟨a,fun x => norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hf,
      (c.scale (mul_nonneg hp hn) hn (le_mul_of_one_le_left hn hc)).mono
        (le_mul_of_one_le_left (mul_nonneg hp hn) hl) (mul_nonneg hp hn)⟩
end
end CoulombR3.Section2.Background.Picard.Tower
