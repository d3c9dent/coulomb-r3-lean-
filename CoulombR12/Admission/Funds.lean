import CoulombR12.Admission.Offer
import CoulombR12.Seeds.Invoice

/-! Build the measurable test and pay its internal cost while preserving the original time request. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Admission
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {o : Bool}
    {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {q₀ : Branch H}

variable {η v C : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}



open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)


open TreeVolume (project Held)
open Specification (Lengths Routes)
open Volume (tagged paired)
open FirstEquality (coefficient)
open Coordinates.Range (LocalLock)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Chords (inside outside)
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts}
    {a₀ : Specification.Route w H}
    {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ θ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q} {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}
open scoped CoulombR12.Volume

open TreeVolume (Config pack Cell observedTimes)
open FirstEquality (picture code picture_meas code_meas)
open Restriction (localCost)
open MixedPins (equal)
variable {s : ℝ} {D₂ : Finset (Ed q₀)}
    {ν : Ed q₀ → Measure RoughPin}
    {p₀ p₁ : Ed q₀ → RoughPin} {z : PhasePoint}
    {X₁ X₂ : Config (Ed q₀)} {h₀ h₁ : Config (Ed q₀) → ℝ≥0∞}
open MixedPins (totalPrice weakPrice)
open FirstEquality (fixed_edge)
open Specification (Seat)
variable {p₂ : Seat a₀} {h : Config (Ed a₀.q) → ℝ≥0∞}
    {t₁ : Times a₀.q} {U₁ : Set (Ed a₀.q)} {x₂ : State n}
    {p₂' : Ed a₀.q → RoughPin} {z₁ : PhasePoint}
open TreeVolume (scene Related)
open Volume (Realizes)
open Specification (omittedIntegral probabilities stitch)
open Selection (Codes decode)
open Counting (feasible)
variable {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F} {p : 0 < (n:ℝ)}
open Seeds (Test Accepted Compatible internal read Inner observe graphOf)
open FirstEquality (Known project_meas)
open Measured (times points Data Ready)
variable {J₀ : ℕ} {root : H.verts}
  {T₁ : Set (X₀ × Pins.Times n)} {U : Volume.Shell a₀.q → Config (Ed a₀.q) → ℝ≥0∞}
  {Y W₂ K₂ : ℝ≥0∞} {R₂ : (Ed a₀.q → RoughPin) → Set PhasePoint}

variable {m : MeasurableSet T₁}
    (acc : Eligible obs cal₀ d M ε k b a₀ o m)
    (init : ∀ x : X₀, ∀ j, x.val j ∈ J₁)
    (reach : Reaches obs cal₀ d M ε v k b J₁ a₀ o T₁ root R₂)
    (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (pr : Proper a₀.q.order) (cut : a₀.cut = none) (width : 2 ≤ C₀)
    (hr : root ∈ a₀.J.verts)
    (len : a = A.Tbar) (edges : (graphOf a₀).edgeSet.ncard ≤ J₀)
    (bill : ∀ g, MeasurableSet (R₂ g) ∧ volume (R₂ g) ≤ Y)

/-- The local test must cover all admissible original times. Its correctness and
its upper bound are proved before choosing the request or its multiplicity. -/
def Funds (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε θ v : ℝ) (k b : ℕ)
    (a₀ : Specification.Route w H) (T₁ : Set (X₀ × Pins.Times n)) (K₂ W₂ : ℝ≥0∞) :=
  ∃ u : Test a₀, u.Valid obs cal₀ d M ε k b ∧ u.Costs (F:=F) cal₀ A θ v K₂ ∧
    ∀ (x : X₀) (T₀ : Set (Pins.Times n)) (B₀ : ℝ≥0∞),
      Dates.Schedule cal₀ A w.p d M (obs.paths x) →
      (∀ t ∈ T₀, (x,t) ∈ T₁) →
      Restriction.corrected F.base A a₀.q a₀.F (internal a₀) obs.hn (obs.hc x) * B₀ ≤ W₂ →
      u.Transfer F.base A M v obs.hn (obs.hc x) x.val T₀ B₀

include acc init reach r₀ pr width hr len edges bill in
theorem funds (h : A.ψ ≤ 0.00000000001) (dv : v ≤ 0.00000000001) (vp : 0 ≤ v)
    (price : 10*θ+24*v*w.g ≤ Unforced.gain/2)
    (pay : W₂ * Y ≤ K₂ * FirstEquality.power n (-1-Unforced.gain)) :
    Funds obs cal₀ d M ε θ v k b a₀ T₁
      (K₂ * ENNReal.ofReal (Volume.ceiling w F.base A)^J₀) W₂ := by
  choose G mg sub cost using offer acc init reach r₀ pr width hr len edges bill
  let U (L : Volume.Shell a₀.q) := Interior.weight (internal a₀) (G L) W₂
  have mu (L) : Measurable (U L) := Interior.measurable_weight (mg L)
  refine ⟨trial obs a₀ o m mu,valid acc mu,?_,?_⟩
  · intro p l
    let L := decode p a₀.q a₀.F l
    exact Interior.pay r₀.limit.n₁ h dv vp price (mg L) (cost L) pay
  intro x T B sch incl paid
  refine Seeds.ordinary (b:=b) (k:=k) (Λ:=Λ) (ε:=ε) (D:=D) (Z:=Z) (β:=β) sch
    (fun t u => ⟨(x,t),incl t u,rfl⟩) (fun t u => (acc x t (incl t u)).real) ?_
  intro t u L s z rel
  let q := pack (project a₀.q t) z
  have pin : ((x.val,t),q) ∈ witnesses obs a₀ v T₁ L :=
    ⟨⟨(x,t),⟨incl t u,s⟩,rfl⟩,(Restriction.identify
      (acc x t (incl t u)).real (obs.initial x)).mpr rel⟩
  have ok : read (internal a₀) q ∈ G L := sub L ⟨_,pin,rfl⟩
  change _ ≤ Interior.weight (internal a₀) (G L) W₂
    (Seeds.extend (internal a₀) (read (internal a₀) q))
  rw [Interior.weight,Seeds.read_extend,indicator_of_mem ok]
  exact paid

end
end CoulombR12.Admission
