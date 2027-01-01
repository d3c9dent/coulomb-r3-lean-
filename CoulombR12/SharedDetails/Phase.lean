import CoulombR12.SharedDetails.Witness

/-! Any two separated first witnesses determine the same pair of comparison flights on the entire short interval. The witnessing velocities may differ. -/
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

def discrepancy (P : Density T) (A B : Rectangular.Choice) (r : ℝ) :=
  ‖(P.move 0 r A.2.2.2).1 - (P.move 0 r B.2.2.2).1‖ +
  ‖(P.move 0 r A.2.2.2).2 - (P.move 0 r B.2.2.2).2‖

def Apart (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (J : Set ℝ)
    (l : Launch) (u₁ u₂ : R3) (A B : Rectangular.Choice) :=
  ∃ s ∈ times P K R d D p J l u₁ u₂ A B, ∃ t ∈ times P K R d D p J l u₁ u₂ A B,
    p^(0.04:ℝ) ≤ |t-s|

theorem phase (ha : l.1 ∈ Icc 0 T) (hj : Short P J)
    (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D) (fits : fitsPart P D p B.1 B.2)
    (h : Apart P K R d D p J l u₁ u₂ A B) (hr : r ∈ Icc 0 T) :
    dist (P.move 0 r A.2.2.2) (P.move 0 r B.2.2.2) ≤ matchCost P R D*p^(0.39:ℝ) := by
  obtain ⟨s,ys,t,yt,sep⟩ := h
  obtain ⟨hs,a⟩ := position ha hj hp hu dn fits ys
  obtain ⟨ht,b⟩ := position ha hj hp hu dn fits yt
  rw [←dist_eq_norm] at a b
  exact near_phase (Y:=part A.1 A.2) (Y':=part B.1 B.2) hj hp hs ht a b sep hr

theorem uniform (ha : l.1 ∈ Icc 0 T) (hj : Short P J)
    (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D) (fits : fitsPart P D p B.1 B.2)
    (h : Apart P K R d D p J l u₁ u₂ A B) :
    sSup (discrepancy P A B '' (Icc 0 T ∩ J)) ≤ 2*matchCost P R D*p^(0.39:ℝ) := by
  have exists_s : (Icc (0:ℝ) T ∩ J).Nonempty := by
    obtain ⟨s,⟨v,t,y,_⟩,_⟩ := h
    exact ⟨s,y.1⟩
  apply csSup_le (exists_s.image _)
  rintro _ ⟨r,hr,rfl⟩
  have a := phase ha hj hp hu dn fits h hr.1
  rw [dist_eq_norm] at a
  rw [mul_assoc,two_mul]
  exact add_le_add ((norm_fst_le _).trans a) ((norm_snd_le _).trans a)

end
end CoulombR12.SharedDetails
