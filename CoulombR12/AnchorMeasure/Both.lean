import CoulombR12.AnchorMeasure.Measurement

/-! Root and relative restrictions in a joint section of the old measurements. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AnchorMeasure
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v 2 k b n J₁)
    (a₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (a₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (lim : Limit F w cal A Λ d M ε D Z v χ n)
    (pr : Successive.Proper a₀.q.order)
    (mem : j ∈ internal a₀) (pair : paired a₀.q j)
    (l : z₁ ∈ closedBall (history P 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r : z₂ ∈ closedBall (history P 0 (a₀.turn.child j)) (boxScaleP0 n v))
    (l' : z₁ ∈ closedBall (history Q 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r' : z₂ ∈ closedBall (history Q 0 (a₀.turn.child j)) (boxScaleP0 n v))

open Returns.Chart (Twin)
open FullMark (inverse exponent)
open Interior (size size_center innerLaw)
variable {p : PhasePoint × PhasePoint} {g g₁ : Ed a₀.q → RoughPin}
    {u : PhasePoint} {E : Set (PhasePoint × PhasePoint)}
    (price : FullMark.Prices F w cal A M 2 v η n J₁)
variable {y : PhasePoint} {G : Ed a₀.q → RoughPin} {q : RoughPin}
    {u₀ : Set RoughPin} {S : Set (Inner (internal a₀))}
    {W Y : ℝ≥0∞}

def Both (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b : ℕ)
    (J₁ : Set PhasePoint) (a₀ : Specification.Route w H) (o : Bool)
    (L : Volume.Shell a₀.q) (j : Ed a₀.q) (p : PhasePoint × PhasePoint)
    (g : Ed a₀.q → RoughPin) (z : PhasePoint) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (f : Ed a₀.q → RoughPin),
    Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L (times f) (points f z) P hn hc ∧
    (∀ i ∈ internal a₀, f i = g i) ∧
    p.1 ∈ closedBall (history P 0 (a₀.turn.father j)) (boxScaleP0 n v) ∧
    p.2 ∈ closedBall (history P 0 (a₀.turn.child j)) (boxScaleP0 n v)

lemma Both.live (h : Both F w cal A Λ β d M ε D Z v k b J₁ a₀ o L j p g u) :
    Interior.Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L (a₀.turn.father j) p.1 g u := by
  obtain ⟨P,hn,hc,t,d,h,l,_⟩ := h
  exact ⟨P,hn,hc,t,d,h,l⟩

lemma Both.center (h : Both F w cal A Λ β d M ε D Z v k b J₁ a₀ o L j p g u) :
    Center F w cal A Λ β d M ε D Z v k b J₁ a₀ o L j p := by
  obtain ⟨P,hn,hc,t,d,_,l,r⟩ := h
  exact ⟨P,hn,hc,_,_,d,l,r⟩

include r₀ pair mem lim pr in
lemma pin_diameter (q q' : RoughPin)
    (h : Both F w cal A Λ β d M ε D Z v k b J₁ a₀ o L j p (update g j q) z₁)
    (h' : Both F w cal A Λ β d M ε D Z v k b J₁ a₀ o L j p (update g j q') z₂) :
    dist q.2 q'.2 ≤ 2 * SingleAnchor.span F w Z k b n χ := by
  obtain ⟨P,hn,hc,f,d,h,l,r⟩ := h
  obtain ⟨Q,_,hc',f',d',h',l',r'⟩ := h'
  have mv : Interior.Moved a₀ (times f) (times f') := by
    intro i m ne
    by_cases e : i = j
    · subst i
      exact d.real.pair_tag _ pair
    exact (ne (congrArg Prod.fst ((h i m).trans (by rw [h' i m,update_of_ne e,update_of_ne e])))).elim
  have t := measured r₀ d d' lim pr mem pair l r l' r' mv
  change dist (f j).2 (f' j).2 ≤ _ at t
  rwa [h j mem,h' j mem,update_self,update_self] at t

end
end CoulombR12.AnchorMeasure
