import CoulombR12.ExteriorBounds.Supports

/-! All hypotheses concerning one cyclic history follow from the original sample and the selected graph. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

structure Regime (w : Coordinates.Range) (D : Calibration B) (A : Settings) : Prop where
  inheritZ : A.ζ = w.ζ
  small : 10*A.a ≤ A.ζ/4
  room : Scales.maximum w ≤ min A.κ (10*A.a)
  power : A.ψ/1000 ≤ A.ζ
  bar : A.Tbar ≤ 1
  tol : A.ε = D.tol
  narrow : A.ψ < 1/1000
  gamma : w.γ < A.ψ/2
  fine : w.p.nu < A.ψ/10^8
  inflation : Graph.inflation B A.ψ ≤ 1

def Recorded (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Settings) (Λ : Finset ℝ) (d M ε D₀ Z : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {H : Full n}
    {β : ℝ}, Response.Sample F w cal A Λ β d M ε D₀ Z H hn hc →
      Record cal w A Λ d M (labels hn hc)

lemma Regime.positive (h : Regime w D A) : 0 < A.ζ := by
  rw [h.inheritZ]
  exact w.lower.trans w.upper

lemma Regime.shrink (h : Regime w D A) : Mixed.Fine w.p A.ψ :=
  ⟨h.fine,by linarith [h.narrow]⟩

lemma Regime.spread (h : Regime w D A) (p : Scales.Tiny w ε) : 2*ε < A.ζ := by
  rw [h.inheritZ]
  exact (tiny p).2

theorem recorded (F : FlowData a σ) (cal : Calibration F.base) (h : Regime w cal A)
    (delta : w.δ' ≤ w.p.deltaStar) (sl : Dates.Slots w Λ d) (hm : 1 ≤ M) (ε D₀ Z : ℝ) :
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D₀ Z n →
      Pruning.SmallTrees w D₀ Z (Lag.length w) n → Recorded F w cal A Λ d M ε D₀ Z n := by
  have p : 0 < Scales.maximum w := (Lag.apart w).1.trans (Lag.apart w).2.1
  have u : 0 ≤ A.κ ∧ 0 ≤ 10*A.a := le_min_iff.mp (p.le.trans h.room)
  obtain ⟨_,_,_,_,o⟩ := Graph.of_past.{0} (D:=D₀) (Z:=Z) w delta cal A h.bar h.tol
    h.narrow h.gamma w.hc Λ
  filter_upwards [o,CycleMix.prices cal w A,Lag.bounds cal h.inheritZ u.1 (by linarith [u.2]) hm,
    Moments.all_lanes cal A h.tol sl h.fine hm] with n z price bd ln term tr P hn hc H β s
  obtain ⟨_,x,v,g⟩ := s.actual
  have out := z term (P:=P) ⟨g.past,_,_,trial F.extended n,x.val,P.t₁,g.orbit,v.start⟩
  obtain ⟨Ω,m,U,o',t,y⟩ := out.priorData.data
  rw [←s.data.size] at price bd
  exact ⟨⟨s.data,hn,price,h.positive,h.small,h.power,Ω,m,U,o',t,_,y⟩,
    ln 0 (Nat.zero_le _) s.data (s.tests _ (Nat.zero_le _)),bd,Pruning.safe g,
    Pruning.trees g delta term tr⟩


end
end CoulombR12.ExteriorBounds
