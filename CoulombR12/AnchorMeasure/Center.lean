import CoulombR12.AnchorMeasure.Initial

/-! The two time-zero phase balls have the original joint mark price. The shear is a translation at each fixed first phase. -/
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

def Center (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b : ℕ)
    (J₁ : Set PhasePoint) (a₀ : Specification.Route w H) (o : Bool)
    (L : Volume.Shell a₀.q) (j : Ed a₀.q) (p : PhasePoint × PhasePoint) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (v₁ : Times a₀.q) (y₁ : Phases (Ed a₀.q) × PhasePoint),
    Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc ∧
    p.1 ∈ closedBall (history P 0 (a₀.turn.father j)) (boxScaleP0 n v) ∧
    p.2 ∈ closedBall (history P 0 (a₀.turn.child j)) (boxScaleP0 n v)

def density (B : VlasovBackground) (A : Graph.Settings) (N Q : ℝ) :=
  ENNReal.ofReal (N*Volume.flat B A N Q)

theorem shear :
    MeasurePreserving (fun a : PhasePoint × PhasePoint => (a.1,a.2-a.1)) volume volume :=
  (MeasurePreserving.id (volume : Measure PhasePoint)).skew_product (g:=fun y x => x-y)
    (measurable_snd.sub measurable_fst)
    (Eventually.of_forall fun y => by
      simp only [sub_eq_add_neg]
      exact ((measurePreserving_add_right volume (-y.1)).prod
        (measurePreserving_add_right volume (-y.2))).map_eq)

include r₀ pair price in
theorem paired_cost (live : ∀ p ∈ E, Center F w cal A Λ β d M ε D Z v k b J₁ a₀ o L j p) :
    inverse F.base A n (L.speed j) * (density F.base A n (L.speed j) * volume E) ≤
      power n (exponent A v η) := by
  rcases E.eq_empty_or_nonempty with e|⟨p,k⟩
  · rw [e,measure_empty,mul_zero,mul_zero]; exact bot_le
  obtain ⟨_,_,_,_,_,a,_⟩ := live p k
  have tag := a.real.pair_tag _ pair
  have sc := Data.scale r₀.toFrame a tag
  refine le_trans ?_ (price.pair _ sc.pos)
  apply mul_le_mul_right
  apply mul_le_mul_right
  let f := fun t : PhasePoint × PhasePoint => (t.1,t.2-t.1)
  refine (measure_mono (Set.subset_preimage_image f E)).trans
    ((shear.measure_preimage_le (f '' E)).trans ?_)
  apply price.volume.pair _ 0 sc (Data.bounds a tag).1 F.origin
  rintro _ ⟨q,h,rfl⟩
  obtain ⟨_,_,_,_,_,u,m,b⟩ := live q h
  exact initial r₀ u pair m b

end
end CoulombR12.AnchorMeasure
