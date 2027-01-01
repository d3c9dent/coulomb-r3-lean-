import CoulombR12.Exceptional.TimeSlope

/-! Joint continuity of the variational columns, obtained by taking
uniformly accurate difference quotients, including at both time endpoints. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move

theorem clipped (P : Density T) (h : 0 ≤ T) (a t : ℝ) :
    P.move a t = P.move (Density.clip h a) (Density.clip h t) := by
  funext z
  rw [P.move_eq (Density.clip h a).property (Density.clip h t).property,
    Density.move,dite_eq_left h]
  rfl

theorem global_taylor (P : Density T) (h : 0 ≤ T) (a t : ℝ) (z w : PhasePoint) :
    ‖P.move a t (z+w) - P.move a t z - dFlow P a t z w‖ ≤ Taylor P * ‖w‖^2 := by
  rw [dFlow,clipped P h a t]
  exact dFlow_taylor P (Density.clip h a).property (Density.clip h t).property z w

variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma continuous_tangent {F : ℝ → X → Y} {G : X → Y} {B : X → ℝ}
    (h : ∀ r : ℝ, Continuous (F r)) (b : Continuous B)
    (e : ∀ (x : X) (r : ℝ), 0 < r → ‖F r x - r • G x‖ ≤ B x * r^2) :
    Continuous G := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff'.mpr ?_
  intro ε ep
  have small := tiny (show (0:ℝ) < 1 by norm_num) (B x+1) (by positivity : 0 < ε/3)
  obtain ⟨r,i,p⟩ := (small.and self_mem_nhdsWithin).exists
  have rp : 0 < r := p
  rw [Real.rpow_one] at i
  have q : 0 < r*(ε/3) := by positivity
  filter_upwards [b.continuousAt.tendsto.eventually_lt_const (lt_add_one (B x)),
    Metric.continuousAt_iff'.mp ((h r).continuousAt (x:=x)) _ q] with y by' hy
  have a := e x r rp
  have u := (e y r rp).trans (mul_le_mul_of_nonneg_right by'.le (sq_nonneg _))
  have d := dist_triangle (r • G y) (F r y) (r • G x)
  have f := dist_triangle (F r y) (F r x) (r • G x)
  rw [dist_comm (r • G y) (F r y),dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos rp,
    dist_eq_norm (F r y) (r • G y)] at d
  rw [dist_eq_norm (F r x)] at f
  rw [dist_eq_norm]
  apply lt_of_mul_lt_mul_left _ rp.le
  linarith only [a,u,d,f,hy,mul_lt_mul_of_pos_left i rp,sq_nonneg r]

theorem dFlow_cont (P : Density T) (h : 0 ≤ T) {a t : X → ℝ} {z w : X → PhasePoint}
    (ha : Continuous a) (ht : Continuous t) (hz : Continuous z) (hw : Continuous w) :
    Continuous fun x => dFlow P (a x) (t x) (z x) (w x) := by
  let F (r : ℝ) (x : X) :=
    P.move (a x) (t x) (z x+r • w x) - P.move (a x) (t x) (z x)
  refine continuous_tangent (F:=F) (B:=fun x => Taylor P * ‖w x‖^2)
    (fun r => (P.move_cont ha ht (hz.add ((continuous_const (y:=r)).smul hw))).sub (P.move_cont ha ht hz))
    ((continuous_const (y:=Taylor P)).mul (hw.norm.pow 2)) ?_
  intro x r rp
  have g := global_taylor P h (a x) (t x) (z x) (r • w x)
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos rp,mul_pow] at g
  exact g.trans_eq (by ring)

theorem blockA_cont (P : Density T) (h : 0 ≤ T) {a t : X → ℝ} {z : X → PhasePoint} {w : X → R3}
    (ha : Continuous a) (ht : Continuous t) (hz : Continuous z) (hw : Continuous w) :
    Continuous fun x => blockA P (a x) (t x) (z x) (w x) :=
  (dFlow_cont P h ha ht hz (hw.prodMk (continuous_const (y:=(0:R3))))).fst

theorem blockB_cont (P : Density T) (h : 0 ≤ T) {a t : X → ℝ} {z : X → PhasePoint} {w : X → R3}
    (ha : Continuous a) (ht : Continuous t) (hz : Continuous z) (hw : Continuous w) :
    Continuous fun x => blockB P (a x) (t x) (z x) (w x) :=
  (dFlow_cont P h ha ht hz ((continuous_const (y:=(0:R3))).prodMk hw)).fst

end Exceptional
end
end CoulombR12
