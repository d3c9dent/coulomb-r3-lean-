import CoulombR12.JumpArc.Entry

/-! An incoming anchor clipped at zero, with a tail cutoff from the secondary height. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpArc
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}

def slope (c C₇ : ℝ) := c/(1+C₇/c)

lemma slope_pos (cp : 0 < c) (b : 0 ≤ C₇) : 0 < slope c C₇ := by
  unfold slope;positivity

structure Center (f : Profile P e.left e.right) (C₇ s H : ℝ) : Prop where
  date : s ∈ Icc 0 P.t₁
  central : P.r e.left e.right s ≤ C₇*f.p
  small : H ≤ f.lag/2
  long : radius P.N f.Q ≤ f.Q*H

variable (g : Center f C₇ s H)
include g
lemma Center.one : 1 ≤ C₇ := f.pin_one g.date g.central

lemma Center.pos : 0 < slope f.c C₇ := slope_pos f.hc (zero_le_one.trans g.one)

lemma Center.short : 0 < H :=
  pos_of_mul_pos_right ((Marks.radius_pos P.hN f.hQ).trans_le g.long) f.hQ.le

lemma Center.near (ht : t ∈ Icc 0 P.t₁) (h : H ≤ |t-s|) (l : |t-s| ≤ f.lag) :
    slope f.c C₇ * radius P.N f.Q < P.r e.left e.right t := by
  exact (mul_lt_mul_of_pos_left ((g.long.trans (mul_le_mul_of_nonneg_left h f.hQ.le)).trans_lt
    (lt_add_of_pos_left _ f.p_pos)) g.pos).trans_le (f.radial_profile_at_pin g.date g.central t ht l).1

lemma Center.capped : slope f.c C₇ * C₇ ≤ 1 := by
  have k := zero_lt_one.trans_le g.one
  have cp := f.hc
  rw [slope,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  have u : C₇ ≤ C₇/f.c := (le_div_iff₀ cp).mpr (mul_le_of_le_one_right k.le f.law.cu)
  linarith only [u,mul_le_of_le_one_left k.le f.law.cu]

lemma Center.low : slope f.c C₇ ≤ 1 :=
  (le_mul_of_one_le_right g.pos.le g.one).trans g.capped

lemma Center.incoming (ss : f.ss ≤ 1) :
    Arc f s (s - min H s) 0 H (slope f.c C₇) := by
  have sp := g.date.1
  have q := f.hQ
  have np := P.hN
  have d : 0 ≤ min H s := le_min g.short.le sp
  have v : s-min H s ∈ uIcc s 0 := by
    rw [uIcc_of_ge sp]
    exact ⟨sub_nonneg.mpr (min_le_right ..),sub_le_self _ d⟩
  have a : |s-min H s-s| = min H s := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg d]
  have y : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,f.law.time⟩
  refine ⟨g.date,y,v,a.trans_le (min_le_left ..),?_⟩
  rcases le_total s H with h|h
  · left;rw [min_eq_right h,sub_self]
  right
  intro u hu
  have m := SignedFlight.between v hu
  rw [a,min_eq_left h] at m
  have z := uIcc_subset_Icc (uIcc_subset_Icc g.date y v) y hu
  rcases le_total |u-s| f.lag with h|h
  · exact (g.near z m h).le
  have w := f.remote_height g.date g.central ss z h
  have c := zero_lt_one.trans_le g.one
  have p := f.hsep u z
  unfold height at w
  have t : radius P.N f.Q ≤ C₇ * P.r e.left e.right u := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [radius_sq np q,mul_pow]
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at w ⊢
    linarith only [w]
  exact (mul_le_mul_of_nonneg_left t g.pos.le).trans
    (by rw [←mul_assoc];exact mul_le_of_le_one_left p.le g.capped)

end
end CoulombR12.JumpArc
