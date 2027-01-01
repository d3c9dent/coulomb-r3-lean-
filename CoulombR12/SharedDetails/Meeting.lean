import CoulombR12.SharedDetails.Directions
import CoulombR12.SharedDetails.Phase

/-! At any shared velocity, compare the actual last columns and the projected linear data using the same two comparison flights. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SharedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns Rectangular
variable {T a b s t r c d R C p q M L D : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T} {l : Launch} {I J : Set ℝ} {K : Set PhasePoint}
  {Y Y' : Piece} {j j' u₁ u₂ : R3} {e : Site} {A B : Rectangular.Choice}
attribute [local irreducible] Density.move
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

open TargetDetails
def overlap (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (J : Set ℝ)
    (l : Launch) (u₁ u₂ : R3) (A B : Rectangular.Choice) :=
  sectionSet P K R d D p J (l,u₁) A ∩ sectionSet P K R d D p J (l,u₂) B

theorem last_columns (lim : Limits P R D L) (ha : l.1 ∈ Icc 0 T) (hj : Short P J)
    (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D) (fits : fitsPart P D p B.1 B.2)
    (h : Apart P K R d D p J l u₁ u₂ A B)
    (y : Hit P K R d D p J (l,u₁) A v s) (z : Hit P K R d D p J (l,u₂) B v t) :
    let a := jump P l v A.2.2.2 s
    let b := jump P l v B.2.2.2 t
    dist a b ≤ L*p^(0.39:ℝ) ∧ dist (unit a) (unit b) ≤ 2*L*p^(0.39-0.001:ℝ) := by
  have del := hit_delay ha y.1 z.1 hj hp y.2.2 z.2.2
  have e := jump_move (Y:=part A.1 A.2) (Y':=part B.1 B.2) lim ha y.1.1 z.1.1 hp hu del
    (phase ha hj hp hu dn fits h y.1.1) v
  exact ⟨e,directions hp y.2.2.2.2.2.1 z.2.2.2.2.2.1 e⟩

theorem compare (lim : Limits P R D L) (bound : P.M ≤ L) (ha : l.1 ∈ Icc 0 T) (hj : Short P J)
    (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D) (fa : fitsPart P D p A.1 A.2)
    (fb : fitsPart P D p B.1 B.2) (a : ‖u₁‖ ≤ R) (b : ‖u₂‖ ≤ R)
    (small : 4*cap P R D*p^(0.43:ℝ) ≤ p^(0.42:ℝ))
    (h : Apart P K R d D p J l u₁ u₂ A B)
    (hv : v ∈ overlap P K R d D p J l u₁ u₂ A B) :
    PairComparison p L (u₁-v) (u₂-v) := by
  obtain ⟨s,y⟩ := member.mp hv.1
  obtain ⟨t,z⟩ := member.mp hv.2
  exact match_points lim ha y.1 z.1 hj hp hu bound small fa.2.bounds fb.2.bounds
    a b y.2.2 z.2.2 (phase ha hj hp hu dn fb h y.1.1)

end
end CoulombR12.SharedDetails
