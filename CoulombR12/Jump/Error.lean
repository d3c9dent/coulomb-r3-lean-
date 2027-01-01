import CoulombR12.Jump.Pulse

/-! Explicit incoming position and outgoing phase tolerances in the normalized field. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
open Rotation
variable {σ : ℝ} {k : Fork.Leg P} {S : Set R3} {j : R3} {r₁ : SO} {U : Set (R3 × SO)} {Z : ℝ → R3}
attribute [local irreducible] Force.go
variable {F : RoughPin → Force T} {e : RoughPin} {h f b₀ : ℝ}

def factor (P : Density T) := Real.exp ((T-0)*(1+P.M))
def entry (P : Density T) (C h : ℝ) := (C*h+C*h*(T-0+2))*factor P
def error (P : Density T) (C h η : ℝ) := (entry P C h+η+C*h*(T-0+2))*factor P+C*h

theorem inside (g : Admits F e C h η δ) (dp : 0 < δ) : e.1 ∈ Icc 0 T :=
  ⟨dp.le.trans g.inside.1,g.inside.2.trans (sub_le_self _ dp.le)⟩

theorem transfer (P : Density T) (g : Admits F e C h η δ) (dp : 0 < δ)
    (hn : 0 ≤ h) (pn : 0 ≤ η) (cn : 0 ≤ C) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (i : side (e.1+d) e.1 h a) (l : side (e.1+f) e.1 h t) (z : PhasePoint) :
    dist (input P F e a z).1 (P.move a e.1 z).1 ≤ entry P C h ∧
    dist (output P F e a z t)
      (P.move e.1 t (jump (kick F d f e) (P.move a e.1 z))) ≤ error P C h η := by
  have w := inside g dp
  have b := flight (Window.canonical P) hn pn cn ha ht w i l (F e).int g.mass g.tail
    z e.2.1 e.2.2 g.shift
  rw [output,input,Force.go_eq _ _ w ht,Force.go_eq _ _ ha w,P.move_eq ha w,
    P.move_eq w ht,dist_eq_norm]
  have q (y : PhasePoint) (j : R3) : jump j y = (y.1,y.2+j) := by exact Prod.ext (add_zero _) rfl
  rw [q]
  refine ⟨b.1,?_⟩
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans b.2

lemma choose_sign (m : h ≤ |t-σ|) : ∃ d, signed h d ∧ side (σ+d) σ h t := by
  rcases le_abs.mp m with g|g
  · exact ⟨h,Or.inl rfl,Or.inl ⟨rfl,by linarith⟩⟩
  exact ⟨-h,Or.inr rfl,Or.inr ⟨by ring,by linarith⟩⟩

lemma entry_nn (P : Density T) (tn : 0 ≤ T) (cn : 0 ≤ C) (hn : 0 ≤ h) :
    0 ≤ entry P C h := by unfold entry factor; positivity

lemma error_nn (P : Density T) (tn : 0 ≤ T) (cn : 0 ≤ C) (hn : 0 ≤ h) (pn : 0 ≤ η) :
    0 ≤ error P C h η := by have := entry_nn P tn cn hn; unfold error factor; positivity


end
end CoulombR12.Jump
