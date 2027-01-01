import CoulombR12.Rectangular.Shared

/-! The two restrictions in exception:restr, with the same admissible window for the lag, contact, derivative and velocity difference. -/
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

def Hit (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (J : Set ℝ)
    (e : Site) (A : Rectangular.Choice) (v : R3) (t : ℝ) :=
  t ∈ Icc 0 T ∩ J ∧ t ∈ spanI A.2 ∧ smallHit P K R d D p e (part A.1 A.2) v t

theorem restrictions (h : fitsPart P D p A.1 A.2) :
    Hit P K R d D p J e A v t ↔
      t ∈ J ∧ t ∈ spanI A.2 ∧ ‖v‖ ≤ R ∧ pre P e.1 v ∈ K ∧ d ≤ |t-e.1.1| ∧
      dist (pos P (e.1,t) v) (A.1 t) ≤ p ∧
      sigma (matrix P e v A.2.2.2 t) 1 ≤ p^(0.43:ℝ) ∧
      p^(0.001:ℝ) ≤ ‖(P.move e.1.1 t (e.1.2,v)).2 - (P.move 0 t A.2.2.2).2‖ := by
  constructor
  · rintro ⟨⟨_,a⟩,b,c,⟨i,j,k⟩,_,y,z⟩
    exact ⟨a,b,c,i,j,k,z,y⟩
  · rintro ⟨a,b,c,i,j,k,z,y⟩
    exact ⟨⟨⟨h.1.1.trans b.1,b.2.trans h.1.2.2⟩,a⟩,b,c,⟨i,j,k⟩,h.2.near _ b,y,z⟩

theorem member : v ∈ sectionSet P K R d D p J e A ↔
    ∃ t, Hit P K R d D p J e A v t := Iff.rfl

def times (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (J : Set ℝ)
    (l : Launch) (u₁ u₂ : R3) (A B : Rectangular.Choice) :=
  {s | ∃ v t, Hit P K R d D p J (l,u₁) A v s ∧ Hit P K R d D p J (l,u₂) B v t}

theorem position (ha : l.1 ∈ Icc 0 T) (hj : Short P J)
    (hp : 0 < p) (hu : p ≤ 1) (dn : 0 ≤ D) (fits : fitsPart P D p B.1 B.2)
    (h : s ∈ times P K R d D p J l u₁ u₂ A B) :
    s ∈ Icc 0 T ∩ J ∧
    ‖(P.move 0 s A.2.2.2).1 - (P.move 0 s B.2.2.2).1‖ ≤ together P R D*p^(0.43:ℝ) := by
  obtain ⟨v,t,y,z⟩ := h
  have q := Rectangular.targets (Y:=part A.1 A.2) (Y':=part B.1 B.2)
    (R:=R) (s:=s) (t:=t) (v:=v) (u₁:=u₁) (u₂:=u₂) (K:=K) (d:=d)
    ha y.1 z.1 hj hp hu dn fits.2.bounds y.2.2 z.2.2
  rw [dist_eq_norm] at q
  exact ⟨y.1,q⟩

end
end CoulombR12.SharedDetails
