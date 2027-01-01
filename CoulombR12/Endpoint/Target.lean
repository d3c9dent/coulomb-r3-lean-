import CoulombR12.Endpoint.Band

/-! Volume for an arbitrary spatial target by one chart direction and global separation. -/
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

theorem Slice.chord {H : Set R3} (k : Slice P R d C) (c : 0 ≤ C)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hl : d ≤ |b-a|)
    (hx : ‖x‖ ≤ R) (h : MeasurableSet H) (hy : ∀ w ∈ H, ‖w‖ ≤ R ∧ dist y (X P a b x w) ≤ p)
    (hp : 0 < p) (hr : 0 < r)
    (diam : ∀ v ∈ H, ∀ w ∈ H, dist v w ≤ r) :
    volume.real H ≤ C*r^2*(2*p) := by
  rcases H.eq_empty_or_nonempty with e|⟨v,u⟩
  · subst H
    simp only [measureReal_empty]; positivity
  apply k _ ha _ hb hl x v hx (hy v u).1 (2*p) r (by positivity) hr v H h
    (fun w m => mem_closedBall.mpr (diam w m v u))
  intro w m
  refine ⟨(hy w m).1,(dist_triangle _ y _).trans ?_⟩
  rw [dist_comm _ y,two_mul]
  exact add_le_add (hy v u).2 (hy w m).2

theorem Slice.target {H : Set R3} (k : Slice P R d C) (c : 0 ≤ C) (q : Nonnegative P T)
    (hr : 0 < R) (hd : 0 < d) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hl : d ≤ |b-a|) (hx : ‖x‖ ≤ R) (h : MeasurableSet H)
    (hy : ∀ w ∈ H, ‖w‖ ≤ R ∧ dist y (X P a b x w) ≤ p)
    (hp : 0 < p) (j : 0 < r) (i : r ≤ T-|b-a|) :
    volume.real H ≤ 8*C*max (R^2) ((constantD P d)^2) * min p (p^3/r^2) := by
  have n := Variation.positive P d (ha.1.trans ha.2)
  have m := le_max_left (R^2) ((constantD P d)^2)
  have u := le_max_right (R^2) ((constantD P d)^2)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · apply (k.chord c ha hb hl hx h hy hp (show 0 < 2*R by positivity) ?_).trans
    · linarith only [mul_le_mul_of_nonneg_right m (mul_nonneg c hp.le)]
    intro v hv w hw
    rw [two_mul,dist_eq_norm]
    exact (norm_sub_le v w).trans (add_le_add (hy _ hv).1 (hy _ hw).1)
  apply (k.chord c ha hb hl hx h hy hp (show 0 < 2*constantD P d*p/r by positivity) ?_).trans
  · rw [div_pow]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right u c]
  intro v hv w hw
  rw [le_div_iff₀' j]
  apply (mul_le_mul_of_nonneg_right i dist_nonneg).trans
  apply (Variation.two_sided ha hb le_rfl q hd hl x v w).trans
  have e := dist_triangle (X P a b x v) y (X P a b x w)
  rw [dist_comm _ y] at e
  linarith only [mul_le_mul_of_nonneg_left
    (e.trans (add_le_add (hy _ hv).2 (hy _ hw).2)) n.le]

end
end CoulombR12.Endpoint
