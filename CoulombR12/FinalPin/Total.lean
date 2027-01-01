import CoulombR12.FinalPin.Slice

/-! Integrated marked cost, retaining every further conditional saving. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FinalPin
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

open Interior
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
open scoped CoulombR12.Volume
open Volume (laws)
variable (hr : root ∈ a₀.J.verts) {E : Set PhasePoint} {g : Ed a₀.q → RoughPin}
    {Y : ℝ≥0∞} {f : (Ed a₀.q → RoughPin) → ℝ≥0∞}
open FirstEquality (power power_plus power_le)
open Seeds (internal Inner read)
variable {η : ℝ} (price : FullMark.Prices F w cal A M C₀ v η n J₁)

variable {U : Set (PhasePoint × Inner (internal a₀))}
    (m : MeasurableSet U) (mark : j ∈ marks a₀)
    (live : ∀ p g z, z ∈ sectionOf (internal a₀) U p g →
      Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L (a₀.turn.father j) p g z)

def discount (a₀ : Specification.Route w H) (j : Ed a₀.q) (A : Graph.Settings) (v η : ℝ) :=
  Measured.saving n ^ ((marks a₀).erase j).card * power n (FullMark.exponent A v η)

include price r₀ pr width m mark live in
theorem total {J₀ : ℕ} (small : (Seeds.graphOf a₀).edgeSet.ncard ≤ J₀) :
    FullMark.inverse F.base A n (L.speed j) *
      (volume.prod (innerLaw (laws w cal A v L a₀.F) (internal a₀))) U ≤
      Interior.size (Cuts.diameter A n v 1) * discount a₀ j A v η *
        ENNReal.ofReal (Volume.ceiling w F.base A) ^ J₀ := by
  rcases U.eq_empty_or_nonempty with e|⟨⟨p,t⟩,h⟩
  · rw [e,measure_empty,mul_zero]
    exact bot_le
  have k : t.1 ∈ sectionOf (internal a₀) U p (Seeds.extend _ t).1 := by
    change (p,read _ (Seeds.extend _ t)) ∈ U
    rwa [Seeds.read_extend]
  obtain ⟨_,_,_,_,d₁,_,_⟩ := live _ _ _ k
  let C := FullMark.inverse F.base A n (L.speed j)
  have cp : C ≠ 0 := (FullMark.positive _ _ (zero_lt_one.trans_le r₀.limit.n₁) (L.pos j)).ne'
  have cf : C ≠ ⊤ := FullMark.finite F.base A n (L.speed j)
  let B₀ := power n (FullMark.exponent A v η)
  have pay (g : Ed a₀.q → RoughPin) :
      lmarginal (laws w cal A v L a₀.F) (marks a₀) (value (internal a₀) U) g ≤
        tailFee a₀ j A v * (B₀/C) := by
    apply (project_two r₀ pr width m mark live g).trans
    apply mul_le_mul_right
    apply (ENNReal.le_div_iff_mul_le (Or.inl cp) (Or.inl cf)).mpr
    rw [mul_comm]
    exact FinalPin.cost r₀ pr price mark live g
  rw [integrate _ m]
  apply le_trans (mul_le_mul_right (Restriction.const_margin (Finset.filter_subset _ _)
    (measurable_value m) (fun q _ => pay q)) _)
  apply le_trans (mul_le_mul_right (mul_le_mul_right (ordinary r₀ small d₁.real.pair_tag) _) _)
  change C * (tailFee a₀ j A v * (B₀/C) * _) ≤ _
  rw [←mul_assoc C,mul_left_comm C,mul_comm C,ENNReal.div_mul_cancel cp cf]
  unfold tailFee B₀ discount
  rw [mul_assoc (Interior.size _)]

end
end CoulombR12.FinalPin
