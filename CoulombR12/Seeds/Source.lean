import CoulombR12.Seeds.Piece

/-! Reconstruct actual data for every projected sample and supply its finite label. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Seeds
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
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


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
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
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
variable {u : Test a₀} {h₂ : Config (Ed a₀.q) → ℝ≥0∞}
    {x₂' : State n} {μ₁ : Sym2 (Fin n) → Measure ℝ}
open FirstEquality (Known forget)
open MixedPins (graph)
open Selection (Subtree edges_inj levels count Scale get shell)
open Restriction (Prepared Plan Majorant)
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (pay : Selection.Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ G₀ m₁ M₀ J₁ obs)
    {acc : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁}

def event (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε : ℝ) (k b : ℕ)
    (a₀ : Specification.Route w H) (u : Test a₀) (S : Finset (Ed a₀.q))
    (J₂ J₃ : SimpleGraph H.verts) (L₁ : Volume.Shell a₀.q) (P : GroupSystem n) (t : Times a₀.q) :=
  ∃ x : X₀, obs.paths x = P ∧
    Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u obs.hn (obs.hc x) t ∧
    piece obs a₀ S J₂ J₃ L₁ x

include pay in
theorem source (valid : u.Valid obs cal₀ d M ε k b)
    (sub : R ⊆ forget a₀.q '' part obs a₀ S J₂ J₃ L₁ u) :
    Restriction.Source F w cal₀ A Λ β d M ε D Z k b a₀.i J₁ a₀.q a₀.mode u.side
      u.seat.u a₀.F a₀.S a₀.turn u.seat.use L₁ obs.τ (Draws.kernel obs M a₀.i a₀.q) R
      (event obs cal₀ d M ε k b a₀ u S J₂ J₃ L₁) := by
  intro y t z
  obtain ⟨⟨x,s⟩,⟨m,e⟩,l⟩ := sub z
  change (x,project a₀.q s) = (y,t) at l
  cases l
  obtain ⟨x',rfl,h⟩ := valid _ _ m
  obtain ⟨x,c,g⟩ := e
  obtain rfl := Subtype.ext (show x.val = x'.val from g)
  refine ⟨obs.paths x,obs.hn,obs.hc x,obs.initial x,obs.stop x,h.real,h.fit,
    Draws.actual obs M a₀.i a₀.q x,c.2.2.2,h.paid,?_,x,rfl,h,c⟩
  rw [obs.initial]; exact pay.init x

include prep in
lemma cover (hp : 0 < (n:ℝ)) (a₁ : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u obs.hn (obs.hc x₁) t₁) :
    ∃ l : Masks a₀, piece obs a₀ l.1 l.2.1.val l.2.2.1.val (decode hp a₀.q a₀.F l.2.2.2) x₁ := by
  have a (l : Primitive.Level) : graph l σ A (obs.paths x₁) H ≤ a₀.q.tree :=
    fun _ _ e => a₀.sub (MixedPins.forest_at prep.ready prep.delta prep.term prep.ok a₁.real e)
  have z := prep.ready.regular
  obtain ⟨l,f⟩ := scales a₁.sample.data z.reg.fine z.reg.narrow z.thresh a₁.compat hp
  exact ⟨(_,⟨_,a Primitive.full⟩,⟨_,a Primitive.reduced⟩,l),rfl,rfl,rfl,f⟩

end
end CoulombR12.Seeds
