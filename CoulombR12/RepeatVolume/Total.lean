import CoulombR12.RepeatVolume.One

/-! The absolute phase and the remaining signed pins pay only the fixed mass factors. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatVolume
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
open Seeds (internal graphOf)
open Restoration (linkAt no_repeat)
variable {r C : ℝ} {l : ℕ}
open scoped CoulombR12.Volume
open Volume (laws)
open FirstEquality (power power_plus power_le)
open Seeds (Inner read)
open VelocityPath (Smooth Last factor)
variable {p : PhasePoint} {g g' : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    {J₀ : ℕ} {R Y : ℝ≥0∞} {ρ θ h : ℝ}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (cut : a₀.cut = none) (width : 2 ≤ C₀)
    (off : marks a₀ = ∅)
open RepeatPins (Trace Place endPin)
open VelocityVolume (area plain)
open RepeatMeasure (price)
open Returns (Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {u : H.verts} {j₀ : Ed a₀.q}
    {chk : Comparison.Check F S c₀ d₁ D₁ 0 n}
    (site : Place a₀ x y u z j₀ j l)
    (cp : 0 ≤ C) (sc : RepeatHit.Size F w l n)

variable {U : Set (PhasePoint × Inner (internal a₀))}
    (m : MeasurableSet U) (len : a = A.Tbar)
    (live : ∀ p g z₁, z₁ ∈ sectionOf (internal a₀) U p g →
        Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x p g z₁ ∧
        ∃ P, Trace F w A S C chk m₁ a₀ x y u z j₀ j p g P)
include r₀ pr width off site cp sc m len live

lemma portion (g : Ed a₀.q → RoughPin) :
    lmarginal (laws w cal A v L a₀.F) {j} (value (internal a₀) U) g ≤
      Interior.size (Cuts.diameter A n v 1)*price F w A C n * area F w := by
  apply Interior.bound m _ measurableSet_closedBall
  intro p
  by_cases a : p ∈ closedBall (0:PhasePoint) (TreeVolume.spanR F.base w.β + 1)
  · rw [indicator_of_mem a]
    exact choose_pin r₀ pr width off site cp sc m len live g p
  rw [indicator_of_notMem a,lmarginal_singleton]
  refine le_trans (lintegral_mono (g:=fun _ => (0:ℝ≥0∞)) ?_) (by simp)
  intro t
  dsimp only
  rw [show sectionOf (internal a₀) U p (update g j t) = ∅ from
    eq_empty_of_forall_notMem fun z h => a (mem_closedBall_zero_iff.mpr (by
      obtain ⟨_,t⟩ := (live p _ z h).2; exact t.root)),measure_empty]

theorem total (edges : (graphOf a₀).edgeSet.ncard ≤ l) :
    (volume.prod (innerLaw (laws w cal A v L a₀.F) (internal a₀))) U ≤
      Interior.size (Cuts.diameter A n v 1) * (price F w A C n * area F w) *
        ENNReal.ofReal (Volume.ceiling w F.base A) ^ l := by
  rcases U.eq_empty_or_nonempty with e|⟨⟨p,t⟩,h⟩
  · rw [e,measure_empty]
    exact bot_le
  have k : t.1 ∈ sectionOf (internal a₀) U p (Seeds.extend _ t).1 := by
    change (p,read _ (Seeds.extend _ t)) ∈ U
    rwa [Seeds.read_extend]
  obtain ⟨_,_,_,_,d₁,_⟩ := (live _ _ _ k).1
  have u : (internal a₀ \ {j}).card ≤ l :=
    (Finset.card_le_card Finset.sdiff_subset).trans (Seeds.size edges)
  have q : Restriction.mass (laws w cal A v L a₀.F) (internal a₀ \ {j}) ≤
      ENNReal.ofReal (Volume.ceiling w F.base A) ^ l := by
    apply le_trans _ (pow_le_pow_right₀ (Stamped.cap_pos w F.base A) u)
    rw [←Finset.prod_const]
    refine Finset.prod_le_prod fun i h => ?_
    have no := plain off (Finset.mem_sdiff.mp h).1
    rw [Volume.price_eq _ _ _ _ _ _ _ (mt (d₁.real.pair_tag i) no),ite_eq_right no,one_smul]
    exact (r₀.fees.control a₀.q ((Volume.top_pos w).le.trans r₀.lo) r₀.hi i).mass
  rw [integrate _ m,←mul_assoc (Interior.size _)]
  exact (Restriction.const_margin (Finset.singleton_subset_iff.mpr site.last.1)
    (measurable_value m) (fun g _ => portion r₀ pr width off site cp sc m len live g)).trans
    (mul_le_mul_right q _)

end
end CoulombR12.RepeatVolume
