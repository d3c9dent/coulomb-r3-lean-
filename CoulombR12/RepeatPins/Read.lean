import CoulombR12.RepeatPins.Place

/-! Using admission times on internal edges before any resampling or change of clocks. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatPins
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
open PrefixMass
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
open TreeVolume hiding tagged
open Measured (times points)
open PinMoment (pin)
open RepeatTree (Test Alone Floor)
open Primitive (Signal Accurate)
open CommonPath (Fits)
open Unforced (grain)
open Comparison (Facts)
open Volume (tagged paired)
variable {j₀ j₁ : Ed a₀.q} {z₁ p₀ : PhasePoint} {o : Bool} {L₁ : Volume.Shell a₀.q}
    {g₁ : Ed a₀.q → RoughPin} {J₁ : Set PhasePoint}
    {x₀ y₀ z₀ : H.verts} {q₀ : RoughPin}
    (r₀ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    (dat : Measured.Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L₁ (times g₁) (points g₁ z₁) B hn hc)
    (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (ok : MixedPins.room w cal A n)
    (low : ∀ j, -A.Tbar ≤ (g₁ j).1)
    (facts : Facts cal w A B) (acc : Accurate full F w A B)
    (ray : Rays.Ready F cal w A Λ M C n)
    (off : Interior.marks a₀ = ∅)

variable (site : Place a₀ x₀ y₀ r₁ z₀ j₀ j₁ l)
    (seen : Test F A hn hc (graphOf a₀) x₀ y₀ r₁)
    (len : a = A.Tbar)
    (vp : v ≤ 1/100)
    (dp : d ≤ 1/100)
    (read : ∀ j ∈ internal a₀, ∃ J, Dates.Reading F.base A w
      (labels hn hc (label a₀.q j)) J d M (g₁ j).1)
    (start₀ : Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val)
    (out : Repeated.Outbound F A B)
    (paid : (1+2*F.base.C0+2)*grain n ≤ VelocityTest.lag n^2)

include off dat in
lemma ordinary (m : j₁ ∈ internal a₀) :
    ¬Marks.marked F.base A.ψ (labels hn hc (label a₀.q j₁)) ∧ ¬paired a₀.q j₁ := by
  have k := VelocityVolume.plain off m
  exact ⟨mt (dat.real.tags hn hc j₁).mpr k,mt (dat.real.pair_tag j₁) k⟩

include dat off seen read len in
lemma recorded (m : j₁ ∈ internal a₀) (a : label a₀.q j₁ = s(i,j)) :
    ForceTree.Point F A hn hc i j (g₁ j₁).1 d := by
  have p := on_graph m
  have b := (seen.1 _ p).resolve_left (ordinary dat off m).1
  obtain ⟨J,r⟩ := read j₁ m
  rw [a] at p b r
  obtain ⟨_,_,_,s,_⟩ := dat.real.pay
  exact Plain.point s.data len (different p) b r

include dat off vp in
lemma relative (m : j₁ ∈ internal a₀) (a : label a₀.q j₁ = s(i,j)) :
    ‖(orient a₀ j₁ i (g₁ j₁)).2 - Restoration.segment B i j (g₁ j₁).1‖ ≤
      2*grain n := by
  have t := different (a ▸ on_graph m : s(i,j) ∈ (graphOf a₀).edgeSet)
  have b := dat.error (ordinary dat off m).2
  have x : ‖(g₁ j₁).2 - Restoration.segment B (a₀.turn.child j₁).val
      (a₀.turn.father j₁).val (g₁ j₁).1‖ ≤ 2*grain n :=
    b.trans (mul_le_mul_of_nonneg_left
      (fine (by exact_mod_cast (show 1 ≤ n by omega)) vp) (by norm_num))
  unfold orient
  rcases Sym2.eq_iff.mp ((names ..).symm.trans a) with q|q
  · rw [ite_eq_left q.1]
    rwa [q.1,q.2] at x
  have ne := q.1.trans_ne t.symm
  rw [ite_eq_right ne]
  rw [q.1,q.2,TreeVolume.reverse] at x
  change ‖-(g₁ j₁).2-Restoration.segment B i j (g₁ j₁).1‖ ≤ _
  rw [sub_neg_eq_add] at x
  rw [sub_eq_add_neg,←neg_add,norm_neg];exact x

end
end CoulombR12.RepeatPins
