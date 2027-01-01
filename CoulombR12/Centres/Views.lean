import CoulombR12.Centres.Stamp

/-! Uniform access to the two strong-component test groups from the actual stopped pair. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {u : LocalEdge P} {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}

def Views (B : VlasovBackground) (w : Coordinates.Range) (A : Settings) (P : GroupSystem n) :=
  ∀ e : LocalEdge P, ∀ s ∈ Icc 0 P.t₁, View P B w.β A.A s e

def Groups (F : FlowData a σ) (w : Coordinates.Range) (D : Calibration F.base)
    (A : Settings) (Λ : Finset ℝ) (D₀ Z : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {H : Full n}
    {β d M ε : ℝ}, Response.Sample F w D A Λ β d M ε D₀ Z H hn hc → Views F.base w A P

theorem eventually_groups (F : FlowData a σ) (w : Coordinates.Range)
    (D : Calibration F.base) (A : Settings) (Λ : Finset ℝ) (D₀ Z : ℝ)
    (delta : w.δ' ≤ w.p.deltaStar) (bt : A.Tbar ≤ 1) (tol : A.ε = D.tol)
    (tiny : A.ψ < 1/1000) (g : w.γ < A.ψ/2) :
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D₀ Z n → Groups F w D A Λ D₀ Z n := by
  obtain ⟨_,_,_,_,o⟩ := Graph.of_past.{0} (D:=D₀) (Z:=Z) w delta D A bt tol tiny g w.hc Λ
  filter_upwards [o] with n z term P hn hc H β d M ε s e t ht
  obtain ⟨_,x,v,h⟩ := s.actual
  have out := z term (P:=P) ⟨h.past,_,_,trial F.extended n,x.val,P.t₁,h.orbit,v.start⟩
  obtain ⟨_,_,_,_,_,m⟩ := out.priorData.data
  exact view_of_groups m.physical hn A.ap m.bulk.2.1 e ht.1 ht.2

structure Secant (B : VlasovBackground) (w : Coordinates.Range) (C : ℝ) : Prop where
  one : 1 ≤ C
  bound : ∀ {n : ℕ} (hn : 3 ≤ (n:ℝ)) {P Q : GroupSystem n} {A s : ℝ}, 0 < A → s ≤ B.T →
    ∀ e : LocalEdge P, ∀ f : LocalEdge Q, View P B w.β A s e → View Q B w.β A s f →
      ∀ l : Fin (blockCount (n:ℝ)),
      (∫⁻ t in Icc (0:ℝ) s ∩ wordBin B.T hn ⁻¹' {l},
        wordKernel 2 n s (radius e) (radius f) t) ≤
      ENNReal.ofReal (C * A * Real.log n * Real.sqrt
        ((P.blockWeight e.left e.right B.T A l.val + blockList B.T A P e l) *
         (Q.blockWeight f.left f.right B.T A l.val + blockList B.T A Q f l)))

theorem secant (B : VlasovBackground) (w : Coordinates.Range) : ∃ C : ℝ, Secant B w C := by
  obtain ⟨L,_,m⟩ := block_secant B w.β
  refine ⟨max 1 L,le_max_left ..,?_⟩
  intro n hn P Q A s a b e f x y l
  have p := log_pos_of_three_le hn
  refine (m hn a b e f x y l).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right ..) a.le) p.le) (Real.sqrt_nonneg _)

end
end CoulombR12.Centres
