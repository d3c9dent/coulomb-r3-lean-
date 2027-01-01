import CoulombR12.AnchorFlight.Height

/-! Uniform bootstrap room off the principal cell and on it, with no velocity loss for weak encounters. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

lemma square_identity (p : 0 < N) (C χ δ : ℝ) :
    N*(C*R (2*χ) N)^2*N^δ = C^2 * N^(4*χ+δ) := by
  unfold R
  rw [mul_pow,←Real.rpow_mul_natCast p.le,Real.rpow_add p]
  have h : N * N^((-(1/2:ℝ)+2*χ)*((2:ℕ):ℝ)) = N^(4*χ) := by
    nth_rw 1 [←Real.rpow_one N]
    rw [←Real.rpow_add p]
    norm_num
    ring_nf
  rw [←h]
  ring

lemma Sizes.absolute (a : Sizes χ δ μ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*(C*R (2*χ) n)^2*(n:ℝ)^δ < (n:ℝ)^heavy χ δ μ := by
  filter_upwards [Anchor.pay a.below.1 (C^2),eventually_gt_atTop (0:ℕ)] with n h nn
  rwa [square_identity (by exact_mod_cast nn : 0 < (n:ℝ))]

lemma Sizes.relative (a : Sizes χ δ μ) (cal : Calibration B.toVlasovBackground) (C M : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*R (2*χ) n*(1+M) < cal.c*(n:ℝ)^(-(1/3:ℝ)) := by
  have l : -(1/2:ℝ)+2*χ < -(1/3:ℝ) := by linarith only [a.tiny]
  filter_upwards [Anchor.pay l (C*(1+M)/cal.c)] with n h
  rw [div_mul_eq_mul_div,div_lt_iff₀' cal.cp] at h
  exact (show C*R (2*χ) n*(1+M) = C*(1+M)*(n:ℝ)^(-(1/2:ℝ)+2*χ) by
    unfold R;ring).trans_lt h

lemma Peak.band (h : Peak cal e F M δ s) (ht : t ∈ Icc 0 P.t₁)
    (m : 1 < F.Dscale) (win : |t-F.tau| ≤ F.lag) :
    cal.c * (F.Q * |t-s|) ≤ (1+M) * P.r e.left e.right t := by
  have a := h.choice m
  have b := F.near _ ht win
  rw [h.c] at b
  have q := F.hQ
  have d : F.Q * (M*F.h) = M*F.p := by unfold Profile.h;field_simp
  have l := mul_le_mul_of_nonneg_left ((abs_sub_le t F.tau s).trans
    (add_le_add le_rfl ((abs_sub_comm F.tau s).trans_le a))) q.le
  rw [mul_add,d] at l
  refine (mul_le_mul_of_nonneg_left l cal.cp.le).trans ?_
  linarith only [b,mul_le_mul_of_nonneg_left b h.mp,mul_nonneg cal.cp.le F.p_pos.le,
    mul_nonneg (mul_nonneg h.mp cal.cp.le) (mul_nonneg q.le (abs_nonneg (t-F.tau)))]

lemma Peak.slack (h : Peak cal e F M δ s) (a : Sizes χ δ μ)
    (nn : 1 ≤ P.N) (qp : P.N^(-(1/3:ℝ)) ≤ F.Q) (big : P.N^heavy χ δ μ ≤ F.Wscale)
    (cn : 0 ≤ C) (x : P.N*(C*R (2*χ) P.N)^2*P.N^δ < P.N^heavy χ δ μ)
    (y : C*R (2*χ) P.N*(1+M) < cal.c*P.N^(-(1/3:ℝ)))
    (ht : t ∈ Icc 0 P.t₁) :
    C*R (2*χ) P.N * |t-s| < P.r e.left e.right t := by
  have r := F.hsep _ ht
  have k := Rp (2*χ) P.hN
  by_cases far : F.Dscale ≤ 1 ∨ F.lag ≤ |t-F.tau|
  · have u := (x.trans_le big).trans_le (h.distant a.dn nn ht far)
    refine lt_of_le_of_lt (mul_le_of_le_one_right (mul_nonneg cn k.le)
      (durationOnInterval (Icc_subset_Icc_right h.fit h.date) (Icc_subset_Icc_right h.fit ht))) ?_
    by_contra! l
    exact (not_le_of_gt u) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.le l 2) P.hN.le) (by positivity [P.hN]))
  push Not at far
  by_cases z : t = s
  · simpa [z] using r
  have p := abs_pos.mpr (sub_ne_zero.mpr z)
  have g := y.trans_le (mul_le_mul_of_nonneg_left qp cal.cp.le)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+M by linarith [h.mp])
  refine lt_of_lt_of_le ?_ (h.band ht far.1 far.2.le)
  rw [←mul_assoc,mul_comm (1+M),←mul_assoc cal.c]
  exact mul_lt_mul_of_pos_right g p

end
end CoulombR12.AnchorFlight
