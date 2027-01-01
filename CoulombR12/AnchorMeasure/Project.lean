import CoulombR12.AnchorMeasure.Total
import CoulombR12.AnchorMeasure.Normalize

/-! Simultaneous projection over the two phase balls, with a common bound for each admitting section of all remaining pins. -/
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
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {s : Set X} {g₀ : X → Inner (internal a₀)}
    {o₁ o₂ : X → PhasePoint}
    (ms : MeasurableSet s) (mf : Measurable g₀) (mo : Measurable o₁) (mt : Measurable o₂)

def Near (v : ℝ) (n : ℕ) (p : PhasePoint × PhasePoint) (z z' : PhasePoint) :=
  p.1 ∈ closedBall z (boxScaleP0 n v) ∧ p.2 ∈ closedBall z' (boxScaleP0 n v)

def Section (s : Set X) (g₀ : X → Inner (internal a₀)) (j : Ed a₀.q)
    (o₁ o₂ : X → PhasePoint) (v : ℝ) (p : PhasePoint × PhasePoint) (g : Ed a₀.q → RoughPin) :=
  ∃ ξ ∈ s, ∃ q z, g₀ ξ = read (internal a₀) (update g j q,z) ∧ Near v n p (o₁ ξ) (o₂ ξ)

def share (A : Graph.Settings) (v χ η : ℝ) :=
  Interior.overhead A v + loss χ + exponent A v η

include r₀ lim pr mem pair price ms mf mo mt in
theorem project_pair (lim₀ : ReadyBox F w Z k b n χ)
    (live : ∀ ξ ∈ s, ∀ g z, g₀ ξ = read (internal a₀) (g,z) →
      ∀ p, Near v n p (o₁ ξ) (o₂ ξ) → Both F w cal A Λ β d M ε D Z v k b J₁ a₀ o L j p g z)
    (adm : ∀ p, allows (laws w cal A v L a₀.F) (internal a₀ \ {j}) 0 Y
      (Section s g₀ j o₁ o₂ v p)) :
    ∃ t, MeasurableSet t ∧ g₀ '' s ⊆ t ∧
      inverse F.base A n (L.speed j) * innerLaw (laws w cal A v L a₀.F) (internal a₀) t ≤
        power n (share A v χ η) * Y := by
  have : StandardBorelSpace (Inner (internal a₀)) := Interior.standardInner
  have : StandardBorelSpace PhasePoint := standardBorel_of_polish
  let K : Set (X × PhasePoint × PhasePoint) := {u | Near v n u.2 (o₁ u.1) (o₂ u.1)}
  have mk : MeasurableSet K := (measurableSet_le
    (measurable_snd.fst.dist (mo.comp measurable_fst)) measurable_const).inter
      (measurableSet_le (measurable_snd.snd.dist (mt.comp measurable_fst)) measurable_const)
  let r := boxScaleP0 n v
  have vol (ξ : X) : size r * size r ≤ volume (Prod.mk ξ ⁻¹' K) := by
    change _ ≤ volume (closedBall (o₁ ξ) r ×ˢ closedBall (o₂ ξ) r)
    rw [Measure.volume_eq_prod,Measure.prod_prod,size_center,size_center]
  obtain ⟨t,U,ht,mU,real,lower⟩ :=
    Projection.average (innerLaw (laws w cal A v L a₀.F) (internal a₀)) volume ms mf mk
      (fun ξ _ => vol ξ)
  have h := paired_total (β:=β) (o:=o) (L:=L) (Y:=Y) r₀ lim pr mem pair price mU
  have bill : inverse F.base A n (L.speed j) *
      (volume.prod (innerLaw (laws w cal A v L a₀.F) (internal a₀))) U ≤
      old A v n * second F w Z k b n χ * power n (exponent A v η) * Y := by
    apply h
    · intro p g z hz
      obtain ⟨ξ,hξ,e,u⟩ := real p _ hz
      exact live ξ hξ g z e p u
    intro p E m a
    apply adm p E m
    intro g h
    obtain ⟨q,z,hz⟩ := a g h
    obtain ⟨ξ,hξ,e,u⟩ := real p _ hz
    exact ⟨ξ,hξ,q,z,e,u⟩
  have np := zero_lt_one.trans_le r₀.limit.n₁
  have bp : size r ≠ 0 := (measure_closedBall_pos volume (0:PhasePoint)
    (boxScaleP0_pos (d:=v) np)).ne'
  have bf : size r ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨t,ht.meas,ht.sub,?_⟩
  apply (ENNReal.mul_le_mul_iff_right (mul_ne_zero bp bp) (ENNReal.mul_ne_top bf bf)).mp
  rw [mul_left_comm]
  refine (mul_le_mul_right lower _).trans (bill.trans ?_)
  refine le_trans (mul_le_mul_left (mul_le_mul_left
    (mul_le_mul_right (second_bound r₀.limit.n₁ lim.vp lim₀) _) _) _) ?_
  rw [old,Interior.normalize np,share,power_plus np,power_plus np]
  unfold r
  exact le_of_eq (by ring)

end
end CoulombR12.AnchorMeasure
