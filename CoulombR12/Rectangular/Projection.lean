import CoulombR12.Rectangular.Domain

/-! We use exponent 0.42 for the minors. The resulting spatial error still has the required 0.39 exponent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rectangular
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

variable {B B' X : R3 →L[ℝ] R3} {f : R3 →L[ℝ] ℝ} {j y j' y' w : R3}
variable {X' : R3 →L[ℝ] R3} {Q : R3 →L[ℝ] PhasePoint} {w' g : R3} {M : ℝ}

/-- Geometric data at a velocity in the overlap. -/
structure PairComparison (p L : ℝ) (w w' : R3) : Prop where
  length : ‖w‖ ≤ L
  data : ∃ (X B X' B' : R3 →L[ℝ] R3) (Q : R3 →L[ℝ] PhasePoint) (j j' g : R3),
    SplitDerivative X B Q L ∧ ‖g‖ ≤ L ∧ ‖j'‖ ≤ L ∧ ‖X w'‖ ≤ L ∧
    p^(0.001:ℝ) ≤ ‖j‖ ∧
    Flat B (X w - B g) j (p^(0.42:ℝ)) ∧ Flat B' (X' w' - B' g) j' (p^(0.42:ℝ)) ∧
    dist j j' ≤ L*p^(0.39:ℝ) ∧ dist (X w') (X' w') ≤ L*p^(0.39:ℝ)


theorem project_pair (ln : 0 ≤ L) (hp : 0 < p) (hu : p ≤ 1)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ L) (hj : ‖j'‖ ≤ L) (hw : ‖X w'‖ ≤ L)
    (a : Flat B (X w - B g) j (p^(0.42:ℝ)))
    (b : Flat B' (X' w' - B' g) j' (p^(0.42:ℝ)))
    (d : dist j j' ≤ L*p^(0.39:ℝ)) (e : dist (X w') (X' w') ≤ L*p^(0.39:ℝ)) :
    ‖minor f j (X w)‖ ≤ loss L*p^(0.39:ℝ) ∧
    ‖minor f j (X (w-w'))‖ ≤ loss L*p^(0.39:ℝ) := by
  have i := Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num : (0.39:ℝ) ≤ 0.42)
  have up : p^(0.42:ℝ)+3*p^(0.42:ℝ)*‖g‖ ≤ (1+3*L)*p^(0.39:ℝ) :=
    (add_le_add i (mul_le_mul (mul_le_mul_of_nonneg_left i (by norm_num)) hg
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have a₁ := (a.position hf).trans up
  have a₂ := (b.position hf).trans up
  have a₃ := (minor_move hf j (X w') j' (X' w')).trans (add_le_add
    (add_le_add a₂ (mul_le_mul (mul_le_mul_of_nonneg_left d (by norm_num)) hw
      (norm_nonneg _) (by positivity))) (mul_le_mul (mul_le_mul_of_nonneg_left hj
        (by norm_num)) e dist_nonneg (by positivity)))
  have z : ‖minor f j (X w)‖ + ‖minor f j (X w')‖ ≤ loss L * p^(0.39:ℝ) :=
    (add_le_add a₁ a₃).trans_eq (by unfold loss; ring)
  rw [map_sub,map_sub]
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) z,(norm_sub_le ..).trans z⟩

theorem align (L : ℝ) (ln : 0 ≤ L) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (w w' : R3), PairComparison p L w w' →
      p^(0.36:ℝ) ≤ ‖w-w'‖ → ∃ t : ℝ, ‖w + t • (w-w')‖ ≤ p^(0.01:ℝ) := by
  have d := scale_small (by norm_num : (0.001:ℝ) < 0.42) (6*L) zero_lt_one
  have a := scale_small (by norm_num : (0.36:ℝ) < 0.389) (2*(2*L*loss L)) zero_lt_one
  have b := scale_small (by norm_num : (0.01:ℝ) < 0.029) (2*(1+L)*(2*L*loss L)) zero_lt_one
  filter_upwards [d,a,b,self_mem_nhdsWithin,(gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : Set.Iio (1:ℝ) ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds]
    with p pd pa pb pp pu w w' h sep
  have hp : 0 < p := pp
  have pu : p < 1 := pu
  obtain ⟨X,B,X',B',Q,j,j',g,k,hg,hj,hw,pj,y,z,s,t⟩ := h.data
  obtain ⟨f,hf,e⟩ := exists_dual_vector'' ℝ j
  obtain ⟨u,v⟩ := project_pair ln hp pu.le hf hg hj hw y z s t
  have r := approximate_dependence k e pj (by positivity) (y.velocity hf) (by positivity)
    (by linarith only [pd]) u v
  have eq : 2*L*(loss L*p^(0.39:ℝ))/p^(0.001:ℝ) = (2*L*loss L)*p^(0.389:ℝ) := by
    rw [←mul_assoc, mul_div_assoc,←Real.rpow_sub hp]; norm_num
  rw [eq] at r
  obtain ⟨x,q⟩ := near_line h.length sep (by positivity)
    (Real.rpow_le_one hp.le pu.le (by norm_num)) (by unfold loss; positivity)
    (by linarith only [pa]) r
  refine ⟨x,q.trans ?_⟩
  rw [←mul_assoc,mul_div_assoc,←Real.rpow_sub hp]
  norm_num at pb ⊢
  exact pb.le

end
end CoulombR12.Rectangular
