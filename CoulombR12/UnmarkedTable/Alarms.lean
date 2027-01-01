import CoulombR12.UnmarkedTable.Product
import CoulombR12.Marks.Tests

/-! All three physical alarm alternatives. The last row uses only a lower product test, including at the jump time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.UnmarkedTable
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {N a b x y z v u w τ ξ δ j h r B L K C β ψ : ℝ}

open Passages Passages.Angles
variable {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {T Tbar A ℓ : ℝ}

/-- Only the neighbour used in the test has to be in the chosen graph. -/
def Witness (e : LocalEdge P) (T Tbar A ψ b : ℝ) :=
  Marks.neighbor e T Tbar A (P.N^(ψ/2)) P.t₁ →
  ∃ f : LocalEdge P, e.Adj f ∧ P.N^(ψ/2) ≤ Marks.wt f T Tbar A P.t₁ ∧
    Marks.wt f T Tbar A P.t₁ ≤ 2*P.N^b

theorem table (h0 : P.t₀ = 0) (n₁ : 1 ≤ P.N)
    (hit : Marks.noMark e T Tbar A ψ ℓ P.t₁)
    (hi : primary e ≤ 2*P.N^a) (kn : 1 ≤ K)
    (f : e.initialScale*Marks.wt e T Tbar A P.t₁ ≤ K*primary e)
    (bnd : Witness e T Tbar A ψ b) :
    let v := ψ/2
    let ξ := ψ/1000
    let y := secondary e ℓ
    (P.N^(-(v/20)) ≤ y ∧ P.N^(-(v/20)) ≤ 2*P.N^a ∧ P.N^v ≤ 2*K*P.N^(max a b)) ∨
    (P.N^(-(a-ξ)) ≤ 2*y ∧ P.N^(ξ/2) ≤ 2*P.N^a) ∨
    (P.N^(-(a+4*ξ)) ≤ 2*y ∧ P.N^(-2*ξ) ≤ 2*P.N^a ∧ P.N^v ≤ 2*P.N^b) := by
  intro v ξ y
  have yx : y ≤ primary e := (Marks.trace h0 e).bounded ℓ
  have p : 0 < primary e := (Marks.trace h0 e).hpos (Marks.trace h0 e).first_mem
  have g (h : Marks.neighbor e T Tbar A (P.N^(ψ/2)) P.t₁) : P.N^v ≤ 2*P.N^b := by
    obtain ⟨_,_,i,j⟩ := bnd h
    exact i.trans j
  rcases hit with ⟨l,h⟩|h|⟨l,h⟩
  · have z : P.N^(-(v/20)) ≤ y := by rw [show -(v/20) = -ψ/40 by unfold v;ring];exact h
    exact Or.inl ⟨z,z.trans (yx.trans hi),large n₁ kn hi f (l.imp_right g)⟩
  · obtain ⟨s,t⟩ := product P.hN p yx hi (show P.N^ξ ≤ primary e*y from h)
    exact Or.inr (Or.inl ⟨t,s⟩)
  obtain ⟨s,t⟩ := product P.hN p yx hi (show P.N^(-4*ξ) ≤ primary e*y from h)
  rw [show -4*ξ/2 = -2*ξ by ring] at s
  rw [show a- -4*ξ = a+4*ξ by ring] at t
  exact Or.inr (Or.inr ⟨t,s,g l⟩)

end
end CoulombR12.UnmarkedTable
