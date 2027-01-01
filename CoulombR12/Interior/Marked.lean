import CoulombR12.Interior.Member

/-! A projected mark at an arbitrary tested root, with the old root integrated out. -/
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

/-- The exterior pins, the old root and all projected variables are existential.
Only the retained local variables are held fixed. -/
def Live (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b : ℕ)
    (J₁ : Set PhasePoint) (a₀ : Specification.Route w H) (o : Bool) (L : Volume.Shell a₀.q)
    (root : H.verts) (p : PhasePoint) (g : Ed a₀.q → RoughPin) (z : PhasePoint) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (f : Ed a₀.q → RoughPin),
    Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S a₀.turn
      a₀.origin ∅ L (times f) (points f z) P hn hc ∧
    (∀ j ∈ Seeds.internal a₀, f j = g j) ∧ p ∈ closedBall (history P 0 root) (boxScaleP0 n v)

variable {E : Set (Ed a₀.q → RoughPin)}
    (live : ∀ g ∈ E, ∃ z, Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L root p g z)

include r₀ pr width live step in
theorem marked (ref : Ed a₀.q → RoughPin) :
    Volume.laws w cal A v L a₀.F j (MixedPins.sectionSet E S j ref) ≤ Measured.saving n := by
  rcases (MixedPins.sectionSet E S j ref).eq_empty_or_nonempty with e|⟨_,g,t,h,rfl⟩
  · rw [e,measure_empty]
    exact bot_le
  obtain ⟨z₂,Q,hn,hc',q,d₂,a₂,h₂⟩ := live g t
  have fee := Measured.price r₀ (orient d₂ γ) (current step).2
  apply le_trans _ (((preserves a₀ γ j cal A v L).measure_preimage_le _).trans fee)
  apply measure_mono
  rintro _ ⟨f,e,v,rfl⟩
  obtain ⟨z₁,P,_,hc,u,d₁,a₁,h₁⟩ := live f e
  have fr : Frozen a₀ S (times u) (times q) (points u z₁) (points q z₂) :=
    fun i k m => (a₁ i k).trans ((v i m).trans ((h i m).symm.trans (a₂ i k).symm))
  rw [←a₁ j (current step).1]
  exact member r₀ pr step d₁ d₂ fr width h₁ h₂

end
end CoulombR12.Interior
