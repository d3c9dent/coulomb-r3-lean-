import CoulombR12.Encounters.Tail
import CoulombR12.Marks.Transfer
import CoulombR12.Marks.Isolation
import CoulombR12.Hard.Physical

/-! Ordered classification of all edges, including the unmarked restriction for the recent class. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Encounters
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background Passages Passages.Individual
open scoped RealInnerProductSpace Interval
variable {N : ℕ} {P : GroupSystem N} {i j : Fin N} {T s a b ε c D M : ℝ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Passages.Angles Passages.Marks Passages.Mixed
variable {β γ A C Tbar ψ K b₀ : ℝ} {B : VlasovBackground} {d : Calibration B}
  {p : LocalTestParams} {Λ : Finset ℝ}

def ordered (d : Calibration B) (P : GroupSystem N) (Tbar A ψ : ℝ) (p : LocalTestParams) :=
  ∀ e : LocalEdge P, Isolated B e d.tol ∨
    (¬ Isolated B e d.tol ∧ (e.dStar Tbar).real univ ≤ P.N ^ (-p.a/2)) ∨
    (¬ Isolated B e d.tol ∧ ¬marked B ψ e ∧
     P.N ^ (-p.a/2) < (e.dStar Tbar).real univ ∧
     weight e B.T Tbar A ≤ P.N ^ (4*p.sigma) ∧
     e.outsideMass B.T Tbar A ≤ P.N ^ (-(1/1000:ℝ)))

lemma ordered_of_local (h : Local B P d.tol Tbar A p)
    (j : ∀ e : LocalEdge P, marked B ψ e → Isolated B e d.tol) : ordered d P Tbar A ψ p := by
  intro e
  by_cases z : Isolated B e d.tol
  · exact Or.inl z
  right
  rcases le_or_gt ((e.dStar Tbar).real univ) (P.N ^ (-p.a/2)) with a|a
  · exact Or.inl ⟨z,a⟩
  exact Or.inr ⟨z,mt (j e) z,a,((h.classes e).resolve_left z).resolve_left a.not_ge⟩

theorem local_for (h : Calibration.Supply.{u} d β)
    (f : Fine p ψ) (tiny : ψ < 1/1000) (pp : ∀ ν ∈ Λ, 0 < ν) (m : p.nu ∈ Λ)
    (g : γ < ψ/2) (a : 0 < A) (bp : 0 < Tbar) (c : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n}, Prefix.{u} d P β γ A C Tbar ψ Λ p →
      Local B P d.tol Tbar A p ∧ ordered d P Tbar A ψ p := by
  filter_upwards [prepare h f pp m g a bp c,
    all_isolated.{u} (Tbar:=Tbar) (Λ:=Λ) B β f.pos tiny g c a d.ep] with n u v P w
  obtain ⟨Ω,ins,S,y,s,r⟩ := w.data
  have x := (u w).actual
  exact ⟨x,ordered_of_local x (v r w.tests)⟩

/-- Proposition p:local with a choice of constants uniform in the test list. -/
theorem proposition_local (B : VlasovBackground) (β : ℝ) :
    ∃ d : Calibration B, ∀ {Λ : Finset ℝ} {p : LocalTestParams} {ψ γ A C Tbar : ℝ},
    Fine p ψ → ψ < 1/1000 → (∀ ν ∈ Λ, 0 < ν) → p.nu ∈ Λ →
    γ < ψ/2 → 0 < A → 0 < Tbar → 0 ≤ C →
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n}, Prefix.{u} d P β γ A C Tbar ψ Λ p →
      Local B P d.tol Tbar A p ∧ ordered d P Tbar A ψ p := by
  obtain ⟨d,h⟩ := Calibration.exists_uniform.{u} B β
  exact ⟨d,fun {_ _ _ _ _ _ _} => local_for h⟩

end
end CoulombR12.Encounters
