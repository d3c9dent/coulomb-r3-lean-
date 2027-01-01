import CoulombR12.Endpoint.Target

/-! Cubic cost per dyadic layer and linear thickness in the corner core. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Endpoint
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
open Exceptional (blockB axis axis_norm)
open Shooting (speed rank)
open Directional (constant Nonnegative)
open Variation (X scale constantD)
attribute [local irreducible] Density.J Directional.m
set_option synthInstance.maxSize 8192

open Returns
variable {B : ℝ} {o : Observation}

lemma window (P : Density T) (o : Observation) (v : R3) (p R : ℝ) :
    MeasurableSet ({w | dist (pos P o v) (pos P o w) ≤ p} ∩ ball 0 R) :=
  (isClosed_le (continuous_const.dist (pos_cont P continuous_const continuous_id))
    continuous_const).measurableSet.inter measurableSet_ball

theorem core (k : Slice P R d C) (hr : 0 < R) (hp : 0 < p) :
    Shape P R d 0 p (C*R^2*p) := by
  intro o a b h x _ v i
  apply k _ a _ b h _ v x i p R hp.le hr 0 _ (window ..)
  · exact inter_subset_right.trans ball_subset_closedBall
  exact fun _ t => ⟨(mem_ball_zero_iff.mp t.2).le,t.1⟩

def coeff (P : Density T) (R d C : ℝ) := 8*C*max (R^2) ((constantD P d)^2)

lemma coeff_nn (P : Density T) (R d : ℝ) (c : 0 ≤ C) : 0 ≤ coeff P R d C := by
  unfold coeff; positivity

theorem layer (k : Slice P R d C) (c : 0 ≤ C) (q : Nonnegative P T)
    (hr : 0 < R) (hd : 0 < d) (hp : 0 < p) (j : 0 < r) :
    Shape P R d r p (coeff P R d C * (p^3/r^2)) := by
  intro o a b h x l v _
  apply le_trans _ (mul_le_mul_of_nonneg_left
      (min_le_right p (p^3/r^2)) (coeff_nn P R d c))
  apply k.target (y:=pos P o v) c q hr hd a b h x (window ..) _ hp j l
  exact fun _ t => ⟨(mem_ball_zero_iff.mp t.2).le,t.1⟩

theorem layer_cost (k : Slice P R d C) (c : 0 ≤ C) (q : Nonnegative P T)
    (hr : 0 < R) (hd : 0 < d) (hp : 0 < p) (j : 0 < r) :
    (tests T R d).real (band P (r/2) r p) ≤
      (8*(velocities R).real univ ^ 2*coeff P R d C)*p^3 := by
  have a := coeff_nn P R d c
  apply (volume_band j.le (by positivity) (layer k c q hr hd hp (half_pos j))).trans_eq
  field_simp
  ring

end
end CoulombR12.Endpoint
