import CoulombR12.CycleMix.Radial
import CoulombR12.CycleMix.Kernel

/-! The nonisolated copy pays the mixed width cost through its actual boosted weight. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

variable {f g : ℝ → ℝ} {E : Set ℝ}
open Passages.Mixed (kick Control)
variable (np : 0 < N) (r : Regular u f) (t : Regular v g)
    (me : MeasurableSet E) (l : E ⊆ Icc 0 u) (m : E ⊆ Icc 0 v)

structure Diffuse (N Q H W : ℝ) (g : ℝ → ℝ) (v : ℝ) : Prop where
  lower : Q ≤ N^(-(1/7:ℝ)) → 1 ≤ H*N*W*Q^4
  upper : ∀ x ∈ Icc 0 v, (g x)⁻¹ ≤ H*Real.sqrt (N*W)
  trace : impulse N v g ≤ H*Real.sqrt (W/N)

structure Small (N Q H : ℝ) (f : ℝ → ℝ) (E : Set ℝ) : Prop where
  upper : ∀ x ∈ E, (f x)⁻¹ ≤ Real.sqrt (N*Q)
  trace : kick N f E ≤ H*Passages.radius N Q

lemma small (p : 0 < N) (q : 0 < Q) (h : 0 ≤ H) (e : A ≤ 1) (a : Control N Q H A f E) :
    Small N Q H f E := by
  refine ⟨fun x b => (a.sup x b).trans (Real.sqrt_le_sqrt
    (mul_le_of_le_one_right (by positivity) e)),a.square.trans ?_⟩
  exact mul_le_of_le_one_right (by unfold Passages.radius; positivity)
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using e⟩)

include r t me l m

theorem weak (n : 1 ≤ N) (q : 0 < Q) (qu : Q ≤ 1) (w : 0 ≤ W) (h : 1 ≤ H) (z : 0 < ζ)
    (a₀ : 10*a ≤ ζ/4) (full : Q ≤ N^(-ζ/4) → M = ceiling N Q)
    (A₁ : Small N Q H f E) (B₁ : Diffuse N Q H W g v) :
    (∫ x in E, k N f g x) ≤
      4*H^2*Real.sqrt (N^ζ * boost N (toll N Q ξ a) M W) := by
  have np := zero_lt_one.trans_le n
  have hp := zero_lt_one.trans_le h
  have b := (Mixed.kick_le np t m).trans B₁.trace
  have p := Mixed.kick_nonneg np g E
  have d := Mixed.kick_nonneg np f E
  let V := N^ζ * boost N (toll N Q ξ a) M W
  have wv : W ≤ V := (le_max_left ..).trans
    (le_mul_of_one_le_left (w.trans (le_max_left ..)) (Real.one_le_rpow n z.le))
  have one : oriented N f g E ^ 2 ≤ H^4 * (W/Q) := by
    have b := (first np r t me l m (fun x h => B₁.upper x (m h))).trans
      (mul_le_mul_of_nonneg_left A₁.trace (by positivity))
    exact (pow_le_pow_left₀ (nn np r t me l m) b 2).trans_eq (radial_sq np q w H)
  have two : oriented N f g E ^ 2 ≤ H^2 * Real.sqrt (Q*W) := by
    have c := second np r t me l m A₁.upper (Real.sqrt_nonneg _)
    have i := pow_le_pow_left₀ (nn np r t me l m) c 2
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at i
    refine i.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul A₁.trace b p (d.trans A₁.trace)) (by positivity)).trans_eq ?_)
    exact radial_schwarz np q w H
  have y : oriented N f g E ≤ H^2 * Real.sqrt V := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (w.trans wv),← pow_mul]
    exact boosted n q w h z a₀ full B₁.lower one two
  have y' : oriented N g f E ≤ H^2 * Real.sqrt V := by
    refine (first np t r me m l A₁.upper).trans ((mul_le_mul_of_nonneg_left b
      (Real.sqrt_nonneg _)).trans ((radial_trace np q qu w hp.le).trans ?_))
    exact mul_le_mul (by nlinarith) (Real.sqrt_le_sqrt wv) (Real.sqrt_nonneg _) (by positivity)
  rw [split np r t me l m]
  exact (mul_le_mul_of_nonneg_left (add_le_add y y') (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by dsimp [V]; ring)


end
end CoulombR12.CycleMix
