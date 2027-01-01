import CoulombR12.Wide.Compare

/-! Uniform estimate on all two dimensional sections of the thickened event. -/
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

theorem planar_thick (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D)
    (pp : 0 < p) (pu : p ≤ 1) (hy : Approx P D p Y I)
    (z : PhasePoint) (i k : Axis) (h : Space) :
    planar p (price P R D) {x | h + layout i k x ∈ thick P Y R p I z i k} := by
  intro r u hx
  let X := h + layout i k (r,u)
  obtain ⟨s,hs,m,g,f⟩ := show X ∈ thick P Y R p I z i k from hx
  have c (j : Axis) : ‖col P z X.1 Y s j‖ ≤ price P R D :=
    (col_bound g hs.1 hy.bounds j).trans (price_le P tn rn dn)
  refine ⟨_,_,f,c i,c k,?_⟩
  intro a v hy'
  let Z := h + layout i k (a,v)
  obtain ⟨t,ht,n,q,_⟩ := show Z ∈ thick P Y R p I z i k from hy'
  have eq : Z-X = layout i k ((a,v)-(r,u)) := layout_diff ..
  have b : ‖Z-X‖ ≤ |v-u| + |a-r| := eq ▸ layout_bound i k ((a,v)-(r,u))
  have d := compare dn pp pu hy hs ht g q m n b
  change ‖effect P z X.1.1 X.1.2 Y s (Z-X)‖ ≤ _ at d
  rw [eq,effect_layout] at d
  exact d

theorem slice (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D)
    (pp : 0 < p) (pu : p ≤ 1) (ac : Accurate p (price P R D))
    (ex : ExactLine p (price P R D)) (hy : Approx P D p Y I) (ci : IsClosed I)
    (z : PhasePoint) (i k : Axis) (h : Space) :
    ((times 1).prod (times 1)).real {x | h + layout i k x ∈ thick P Y R p I z i k} ≤
      108 * p^(1.107:ℝ) :=
  square pp pu ac ex ((thick_closed P tn Y R p ci z i k).preimage
    (continuous_const.add (layout_cont i k))) (planar_thick tn rn dn pp pu hy z i k h)

end
end CoulombR12.Wide
