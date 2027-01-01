import CoulombR12.Variation.Interior

/-! Two endpoint variations at once, including zero available time on one side. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

def front (a r : ℝ) (v : R3) := a • r • v
def back (b S r : ℝ) (x w : R3) := (b-S) • r • w - x

namespace Flight
variable (F : Flight P f u j a b)
include F

lemma bridge (hb : b ≤ S) (sT : S ≤ T) (q : Nonnegative P S) (r : ℝ) :
    let v := front a r (u a)
    let w := back b S r (f b) (u b)
    let s := slope a b v w
    0 ≤ score P 0 (line 0 0 (r • u a)) (fun _ => r • u a) 0 a +
      score P 0 (fun t => f t + line a v s t) (fun t => u t + s) a b +
      score P 0 (line S 0 (r • u b)) (fun _ => r • u b) b S := by
  intro v w s
  apply (line_arc _ _ _ F.ha).close (F.corrected v s) (line_arc _ _ _ hb)
    (by simp) _ _ (by simp) sT (fun _ e => by simpa using q _ e)
  · rw [F.start,at_left]
    simp [line,v,front]
  · unfold s
    rw [at_right F.lt]
    simp only [w,back,line,zero_add]
    abel

lemma raw_bound (hb : b ≤ S) (sT : S ≤ T) (q : Nonnegative P S) (r : ℝ)
    (d0 : 0 < d) (h : d ≤ b-a) :
    let v := front a r (u a)
    let w := back b S r (f b) (u b)
    2*r*(a*‖u a‖^2+(S-b)*‖u b‖^2) ≤ ‖f b‖*‖u b‖ +
      (1+P.M*T^2)*r^2*(a*‖u a‖^2+(S-b)*‖u b‖^2) + cost P d*(‖v‖+‖w‖)^2 := by
  intro v w
  have hn := F.ha.trans F.lt.le
  have i := end_cost (P:=P) le_rfl F.ha le_rfl (F.lt.le.trans F.hb)
    (hn.trans F.hb) (r • u a)
  have k := end_cost (P:=P) (hn.trans hb) hb hn sT sT (r • u b)
  have c := (F.bridge hb sT q r).trans (add_le_add (add_le_add i (F.interior d0 h v w)) k)
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
    show ⟪v,u a⟫ = a*(r*‖u a‖^2) by
      unfold v
      rw [front,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq],
    show ⟪w,u b⟫ = (b-S)*(r*‖u b‖^2) - ⟪f b,u b⟫ by
      unfold w
      rw [back,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq] ] at c
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at c
  linarith only [c,(abs_le.mp (abs_real_inner_le_norm (f b) (u b))).1]

end Flight

end
end CoulombR12.Variation
