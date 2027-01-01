import CoulombR12.RepeatTree.Test

/-! Orientation and loss accounting for the two-edge alarm. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)
open Primitive (full high)
open TreeVolume (Ed label)
variable {u z : Fin n} {C₀ : ℝ} {J : Full n} {l : ℕ} {y₁ r₁ : H.verts}

def cost (w : Coordinates.Range) := w.p.a + Binned.extra w

structure Terms (w : Coordinates.Range) (A : Graph.Settings) (η d : ℝ) : Prop where
  ep : 0 < η
  upper : η ≤ 7/10
  caps : 4*w.α < min A.κ (10*A.a)
  small : 100*A.ψ ≤ 1/3
  space : Scales.maximum w < 7/10
  heavy : 3*w.p.sigma < h₀
  loss : cost w ≤ α₀
  bin : d ≤ 1/100

structure Stage (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (hn : 3 ≤ n) (hc : B.cls = fun _ => 0) (β η : ℝ) (k : ℕ)
    (e f : LocalEdge B) (I J : Full n) (i j u : Fin n) : Prop where
  alarm : Repeated.Alarm F w A e f
  gr : Seeds.Grown w F.base A β η k (labels hn hc) I J
  first : name e ∈ I.edgeSet
  second : name f ∈ I.edgeSet
  base : Reduction.loss n (Flight.adjusted F A (labels hn hc)) I ≤ w.p.a
  start : name e = s(i,j)
  peak : name f = s(i,u)

theorem orient (a : e.Adj f) :
    ∃ i j u, name e = s(i,j) ∧ name f = s(i,u) := by
  rcases a.2 with p|p|p|p
  · exact ⟨e.left,e.right,f.right,rfl,by rw [p]; rfl⟩
  · exact ⟨e.left,e.right,f.left,rfl,by rw [p,Sym2.eq_swap];rfl⟩
  · exact ⟨e.right,e.left,f.right,Sym2.eq_swap,by rw [p];rfl⟩
  exact ⟨e.right,e.left,f.left,Sym2.eq_swap,by rw [p,Sym2.eq_swap];rfl⟩

variable (st : Stage F w A hn hc β η k e f I₀ J i j u)
include st
lemma Stage.one : s(i,j) ∈ J.edgeSet :=
  st.start ▸ Subgraph.edgeSet_mono st.gr.done.2.2.1 st.first
lemma Stage.two : s(i,u) ∈ J.edgeSet :=
  st.peak ▸ Subgraph.edgeSet_mono st.gr.done.2.2.1 st.second
lemma Stage.distinct : j ≠ u := by
  rintro rfl
  exact name_ne hn hc st.alarm.1 (st.start.trans st.peak.symm)

include tr
lemma Stage.debt (r : Terms w A η d) :
    Reduction.loss n (Flight.adjusted F A (labels hn hc)) J ≤ cost w :=
  Binned.debt tr r.caps r.ep st.gr st.base

lemma Stage.high :
    (n:ℝ)^(1-3*w.p.sigma) ≤ Graph.values F.base A (labels hn hc) s(i,u) := by
  rw [←st.peak,Binned.own,←tr.setup.size]
  exact Repeated.high tr st.alarm

omit st in
lemma marked (st : Stage F w A hn hc β η k e f I₀ (graphOf a₀) i j u) (r : Terms w A η d) (bd : Binned.Bound F w A B) :
    MarkCost.Strong F A a₀ (3/10) hn hc := by
  refine ⟨s(i,u),st.two,?_,?_⟩
  · rw [←st.peak,name,labels_inverse]
    exact Repeated.unmarked tr st.alarm bd r.small
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
    (by linarith [(VelocityTest.high_sigma w.p).1] : 3/10 ≤ 1-3*w.p.sigma)).trans
    ((Stage.high tr st).trans (Incidence.physical tr _))

end
end CoulombR12.RepeatTree
