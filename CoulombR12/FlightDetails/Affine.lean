import CoulombR12.Variation.Interior

/-! The one-sided affine correction in the endpoint argument, with an explicit bound on the terminal line. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

open Directional (Nonnegative Arc score splice)
open Variation (Flight line line_arc slope at_left at_right cost cost_nn)
variable {f u j : ℝ → R3} {h : ℝ}

def adjust (f u : ℝ → R3) (b h : ℝ) := (-h) • u b - f b

def patched (P : Density T) (f u : ℝ → R3) (a b h : ℝ) :=
  let v := slope a b 0 (adjust f u b h)
  score P 0 (fun t => f t + line a 0 v t) (fun t => u t + v) a b +
    score P 0 (line (b+h) 0 (u b)) (fun _ => u b) b (b+h)

lemma patch_nn (F : Flight P f u j a b) (p : 0 < h) (e : b+h ≤ S) (sT : S ≤ T)
    (q : Nonnegative P S) : 0 ≤ patched P f u a b h := by
  let v := slope a b 0 (adjust f u b h)
  have l := F.corrected 0 v
  have r := line_arc (b+h) 0 (u b) (show b ≤ b+h by linarith)
  have jn : f b + line a 0 v b = line (b+h) 0 (u b) b := by
    unfold v
    rw [at_right F.lt,adjust,line,zero_add,show b-(b+h) = -h by ring]
    abel
  unfold patched
  dsimp only
  rw [←l.score_add P 0 r jn F.ha (e.trans sT)]
  refine (l.join r jn).extend_nn F.ha e sT ?_ ?_ q
  · simp [splice,F.lt.le,F.start]
  simp [splice,show ¬b+h ≤ b by linarith]

lemma tail (P : Density T) (hb : 0 ≤ b) (p : 0 ≤ h) (e : b+h ≤ T) (v : R3) :
    score P 0 (line (b+h) 0 v) (fun _ => v) b (b+h) ≤ h * ((1+P.M*h^2)*‖v‖^2) := by
  have a := line_arc (b+h) 0 v (show b ≤ b+h by linarith)
  apply (Variation.constant_bound a hb e (C:=(1+P.M*h^2)*‖v‖^2) ?_).trans_eq
  · rw [add_sub_cancel_left]
  intro t ht
  have d := Icc_subset_Icc hb e ht
  have y : ‖line (b+h) 0 v t‖ ≤ h*‖v‖ := by
    rw [line,zero_add,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      (norm_nonneg _)
  have k := (Directional.upper P d _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) y 2) P.m_nonneg)
  simp only [Directional.integrand,sub_zero,one_mul]
  linarith only [k]

lemma patch_bound (F : Flight P f u j a b) (p : 0 ≤ h) (e : b+h ≤ T)
    (d₀ : 0 < d) (len : d ≤ b-a) :
    patched P f u a b h ≤
      ⟪f b,u b⟫ + 2 * ⟪(-h) • u b - f b,u b⟫ + h * ‖u b‖^2 +
       cost P d*‖(-h) • u b - f b‖^2 + P.M*h^3*‖u b‖^2 := by
  apply (add_le_add (F.interior d₀ len 0 (adjust f u b h))
    (tail P (F.ha.trans F.lt.le) p e (u b))).trans_eq
  rw [norm_zero,zero_add,smul_zero,inner_zero_left,inner_add_left,real_inner_smul_left,adjust]
  ring

end
end CoulombR12.FlightDetails
