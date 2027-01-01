import CoulombR12.Interior.Cover

/-! A single fixed witness suffices for both block and separate marked sections. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Interior
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

open Measured (Data Ready anchor times points)
variable {γ : Orientation a₀.q} {S : Finset (Ed a₀.q)} {p : PhasePoint}
    {g₁ g₂ : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (step : Opened a₀ γ root S j)
    (d₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (d₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (fr : Frozen a₀ S v₁ v₂ y₁ y₂)
    (width : 2 ≤ C₀) (h₁ : p ∈ closedBall (history P 0 root) (boxScaleP0 n v))
    (h₂ : p ∈ closedBall (history Q 0 root) (boxScaleP0 n v))

include r₀ pr step d₁ d₂ fr width h₁ h₂ in
lemma member :
    switch a₀ γ j (v₁ j,y₁.1 j) ∈
      Measured.cover F w cal A M C₀ v J₁ a₀.i γ 0 a₀.F a₀.S L v₂ Q j := by
  have b := current step
  rw [signed d₁ b.2]
  have data₁ := orient d₁ γ
  have start := at_zero d₁.real.physical_copy.nn d₂.real.physical_copy.nn r₀.limit.n₁ width h₁ h₂
  have cmp := compare d₁.real d₂.real pr d₁.rel d₂.rel r₀ start step fr d₁.shell d₂.shell
  apply cover r₀ data₁ b.2 cmp
  intro pair
  have k : s(γ.child j,γ.father j) ∈ a₀.q.order.R.edgeSet := by
    rw [←γ.names]
    exact pair
  have h := ends γ b.1
  exact block d₁.real d₂.real pr (moved step fr) h.1 h.2 k

end
end CoulombR12.Interior
