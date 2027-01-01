import CoulombR12.Repetition.Multiplier
import CoulombR3.Section2.SyncGaps

/-! Charge the logarithmic interval between an effective cycle level and the level after clipping. The effective level may be higher than the highest surviving cycle. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Lag
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Sync Repetition
variable {x y w M r h z a b A B ρ ε Δ : ℝ}

def width (M w h a : ℝ) : ℝ :=
  if a < w/M then max h ((4*w)⁻¹) else (4*w)⁻¹

def offset (ρ a : ℝ) : ℝ := ρ*(a-1)

lemma width_lower (M w h a : ℝ) : (4*w)⁻¹ ≤ width M w h a := by
  unfold width
  split
  · exact le_max_right ..
  exact le_rfl

lemma width_pos (p : 0 < w) (M h a : ℝ) : 0 < width M w h a :=
  lt_of_lt_of_le (by positivity) (width_lower ..)

lemma absorb (p : 0 < ρ) (l : 1 ≤ a) : ρ + |offset ρ a - 0| = ρ*a := by
  rw [sub_zero,offset,abs_of_nonneg (mul_nonneg p.le (sub_nonneg.mpr l))]
  ring

lemma ratio (p : 0 < ρ) (l : 1 ≤ a) : 1 + |offset ρ a - 0| / ρ = a := by
  rw [sub_zero,offset,abs_of_nonneg (mul_nonneg p.le (sub_nonneg.mpr l)),
    mul_div_cancel_left₀ _ p.ne']
  ring

lemma quarter (xp : 0 < x) (ap : 0 ≤ A) (b : Δ ≤ ε/x)
    (u : A*ε ≤ 1/4) (v : h ≤ A*Δ) : h ≤ (4*x)⁻¹ := by
  refine v.trans ((mul_le_mul_of_nonneg_left b ap).trans ?_)
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right u xp.le).trans_eq (by field_simp)

theorem survive {P : Prop} (hm : 0 < M) (hx : M < x) (hw : x < w)
    (l : 1 ≤ a)
    (active : a < w/M → P ∧ 0 < h ∧ h ≤ (4*x)⁻¹ ∧ 1+z/h ≤ a)
    (live : let d := width M w h a
      ¬ ((4*(d+|offset d a-0|))⁻¹ < x ∧ x ≤ (4*d)⁻¹)) :
    P ∧ 0 < h ∧ h+z ≤ (4*x)⁻¹ := by
  let d := width M w h a
  have xp := hm.trans hx
  have wp := xp.trans hw
  have dp := width_pos wp M h a
  have dn : d ≤ (4*x)⁻¹ := by
    have j := one_div_le_one_div_of_le (show 0 < 4*x by positivity)
      (mul_le_mul_of_nonneg_left hw.le (by norm_num))
    rw [one_div,one_div] at j
    unfold d width
    split
    · exact max_le (active ‹_›).2.2.1 j
    exact j
  have upper : x ≤ (4*d)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by change 0 < 4*width M w h a; positivity)]
    rw [← one_div,le_div_iff₀ (by positivity)] at dn
    linarith
  change ¬ ((4*(d+|offset d a-0|))⁻¹ < x ∧ x ≤ (4*d)⁻¹) at live
  have t : x ≤ (4*(d+|offset d a-0|))⁻¹ := not_lt.mp (fun q => live ⟨q,upper⟩)
  have pd : 0 < d := dp
  have m : d*a ≤ (4*x)⁻¹ := by
    rw [absorb pd l,←one_div,le_div_iff₀ (by positivity)] at t
    rw [←one_div,le_div_iff₀ (by positivity)]
    linarith
  have hi : a < w/M := by
    by_contra! k
    have h₁ := (mul_le_mul (width_lower M w h a) k (by positivity) pd.le).trans m
    rw [show (4*w)⁻¹ * (w/M) = (4*M)⁻¹ by field_simp] at h₁
    exact (inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
      (show 4*M < 4*x by linarith)).not_ge h₁
  obtain ⟨ok,hp,_,v⟩ := active hi
  have hd : h ≤ d := by unfold d width; rw [ite_eq_left hi]; exact le_max_left ..
  refine ⟨ok,hp,le_trans ?_ ((mul_le_mul_of_nonneg_right hd (zero_le_one.trans l)).trans m)⟩
  have o := mul_le_mul_of_nonneg_left v hp.le
  rwa [mul_add,mul_one,mul_div_cancel₀ _ hp.ne'] at o

end
end CoulombR12.Lag
