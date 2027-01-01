import CoulombR12.RepeatTree.Borel
import CoulombR3.Section3.SpeedSeen

/-! Borel test for one heavy pair, all adjoining particles and the repeated observation. -/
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

open FirstEquality (Known Fixed fixed_edge)
def Alone (A : Graph.Settings) (T : ℝ) (B : GroupSystem n) (J : Full n)
    (e : Sym2 (Fin n)) :=
  ∀ i ∈ J.verts, ∀ j, i ≠ j → high full B T A i j → s(i,j) = e

def Test (F : FlowData a T) (A : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (J : Full n) (i j u : Fin n) :=
  Floor F A hn hc J ∧
  (n:ℝ)^(1-h₀) < Graph.values F.base A (labels hn hc) s(i,u) ∧
  Alone A T B J s(i,u) ∧
  B.N^(-(1/1000:ℝ)) ≤ Rt (labels hn hc s(i,j)) T A.Tbar A.A B.t₁

lemma known (len : a = A.Tbar) (small : s(i,j) ∈ J.edgeSet) (big : s(i,u) ∈ J.edgeSet) :
    Known fun x => Test F A obs.hn (obs.hc x) J i j u := by
  have b := Draws.book obs len
  refine Known.both ?_ (Known.both (Known.lt measurable_const
    (b.mass (fixed_edge obs.hn obs.hc big))) (Known.both ?_ (Known.le (b.read.number.pow_const _)
      (repeated (obs:=obs) len (fixed_edge obs.hn obs.hc small)))))
  · exact Known.each fun e m => Known.either (b.mark (fixed_edge obs.hn obs.hc (H:=J) m) _)
      (Known.le measurable_const (b.mass (fixed_edge obs.hn obs.hc (H:=J) m)))
  exact Known.each fun v _ => Known.each fun z ne =>
    Known.imp (Known.lt (b.read.number.pow_const _) (LaunchCost.physical (obs:=obs) len ne))
      (Known.const _)

include tr in
theorem floor_of_debt (h : Reduction.loss n (Flight.adjusted F A (labels hn hc)) J ≤ α₀) :
    Floor F A hn hc J := by
  intro e m
  have b := VelocityTest.loss_floor (by exact_mod_cast (show 1 < n by omega))
    _ (Flight.adjusted_pos tr) h m
  by_cases a : Marks.marked F.base A.ψ (labels hn hc e)
  · exact .inl a
  rw [Flight.adjusted,ite_eq_right a] at b
  exact .inr b

end
end CoulombR12.RepeatTree
