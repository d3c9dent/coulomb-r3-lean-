import CoulombR12.Wide.Average
import CoulombR12.Wide.Translate

/-! Each genuine hit contributes a full time interval after changing to relative launch velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Wide
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
open Rectangular
variable {X B : R3 →L[ℝ] R3} {j g u : R3} {f : R3 →L[ℝ] ℝ}
  {D : ℝ} {l : Launch} {Y : Piece} {I J : Set ℝ} {e : Site}

open Exceptional.Rank (start kick drift drift_nn date_change shifted shifted_norm remainder)
variable {z' : PhasePoint} {w' : R3} {i k : Axis}

def raw (P : Density T) (Y : Piece) (R p : ℝ) (I : Set ℝ) (z : PhasePoint) (i k : Axis) :=
  {l : Launch | ∃ s ∈ Icc 0 T ∩ I, shot P Y R p i k (site P z l.1) l.2 s}

lemma raw_closed (P : Density T) (tn : 0 ≤ T) (Y : Piece) (R p : ℝ) (ci : IsClosed I)
    (z : PhasePoint) (i k : Axis) : IsClosed (raw P Y R p I z i k) :=
  project (isCompact_Icc.inter_right ci)
    (shot_closed P tn Y R p i k ((Rank.site_cont P z).comp continuous_fst.fst)
      continuous_fst.snd continuous_snd)

lemma thick_bound (rn : 0 ≤ R) (pu : p ≤ 1) {h : Space}
    (q : h ∈ thick P Y R p I z i k) : ‖h‖ ≤ T+2*R+1 := by
  obtain ⟨s,hs,m,⟨a,b,c,_⟩,_⟩ := q
  have u : |h.1.1| ≤ T := Rank.test_time (t:=h.1.1) a
  have v := shifted_norm (P.move 0 h.1.1 z).2 h.1.2 b c
  have w := (abs_sub_abs_le_abs_sub h.2 s).trans m
  have y := Rank.test_time hs.1
  have tn := hs.1.1.trans hs.1.2
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (max_le (by linarith) (by linarith)) (by linarith)

lemma thick_time (pp : 0 < p) (pu : p ≤ 1)
    (q : (a,w+(P.move 0 a z).2) ∈ raw P Y R p I z i k) :
    ‖w‖ < 2*R+1 ∧ p ≤ fibre volume (thick P Y R p I z i k) (a,w) := by
  rw [add_comm w] at q
  obtain ⟨s,hs,g⟩ := q
  have n := shifted_norm (P.move 0 a z).2 w g.1.2.1 g.1.2.2.1
  have rn : 0 ≤ R := (norm_nonneg _).trans g.1.2.1
  let A := Prod.mk (a,w) ⁻¹' thick P Y R p I z i k
  have sub : Icc s (s+p) ⊆ A := by
    rintro τ ⟨b,c⟩
    exact ⟨s,hs,abs_le.mpr ⟨by dsimp; linarith,by dsimp; linarith⟩,g⟩
  have t : A ⊆ closedBall (0:ℝ) (T+2*R+1) := fun τ h =>
    mem_closedBall_zero_iff.mpr ((norm_snd_le _).trans (thick_bound rn pu h))
  have f : volume A ≠ ⊤ := ne_top_of_le_ne_top
    ((isCompact_closedBall _ _).measure_lt_top.ne) (measure_mono t)
  refine ⟨by linarith,le_trans ?_ (measureReal_mono sub f)⟩
  rw [Real.volume_real_Icc]
  exact le_max_of_le_left (by linarith)

lemma project_time (tn : 0 ≤ T) (rn : 0 ≤ R) (pp : 0 < p) (pu : p ≤ 1)
    (ci : IsClosed I) (P : Density T) (Y : Piece) (z : PhasePoint) (i k : Axis) :
    p * (launches T R).real (raw P Y R p I z i k) ≤ volume.real (thick P Y R p I z i k) := by
  let E := thick P Y R p I z i k
  have m := (thick_closed P tn Y R p ci z i k).measurableSet
  have b : E ⊆ closedBall (0 : Space) (T+2*R+1) := fun _ h =>
    mem_closedBall_zero_iff.mpr (thick_bound rn pu h)
  have fin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top ((isCompact_closedBall _ _).measure_lt_top.ne) (measure_mono b)
  let μ := launches T (2*R+1)
  have sub : μ.prod (volume : Measure ℝ) ≤ (volume : Measure Space) := by
    unfold μ launches times velocities
    rw [Measure.prod_restrict,Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_le_self
  have q := Rank.translate_test (T:=T) (R:=R) (D:=2*R+1)
    (raw_closed P tn Y R p ci z i k).measurableSet
    (measurableSet_le (measurable_const (a:=p)) (fibre_meas (volume : Measure ℝ) m))
    (P.curve_cont 0 z).snd (fun _ _ _ _ h => thick_time pp pu h)
  obtain ⟨d,e⟩ := fibre_fubini (μ:=μ) (ν:=volume) m (ne_top_of_le_ne_top fin (sub E))
  refine (mul_le_mul_of_nonneg_left q pp.le).trans
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
      d p).trans ?_)
  exact e.symm.trans_le (ENNReal.toReal_mono fin (sub E))

end
end CoulombR12.Wide
