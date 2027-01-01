import CoulombR12.Seeds.Weight

/-! Reconstruction from the observation and the local majorant after dividing by the internal price. -/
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
open Measured (times points)
open Volume (Realizes)
variable {ask₁ : GroupSystem n → Times a₀.q → Prop} {h₂ : Config (Ed a₀.q) → ℝ≥0∞}

def reads (p₂ : Seat a₀) (P : GroupSystem n) (v : Times a₀.q) (s : ℝ)
    (z : Phases (Ed a₀.q) × PhasePoint) :=
  Related a₀.turn a₀.origin p₂.use v (scene a₀.q a₀.i v (p₂.u v) a₀.F a₀.S) s P z

variable (rec₁ : recorded (internal a₀) (boxScaleP0 n v) h h₂)

include rec₁ in
lemma compare (x : X₀) (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o
    t₁ (p₂.u t₁) a₀.F a₀.S (obs.paths x)) {c : ℝ≥0∞}
    (l : ∀ z, reads p₂ (obs.paths x) t₁ (boxScaleP0 n v) z →
      totalPrice F.base A a₀.q a₀.F (internal a₀) obs.hn (obs.hc x) * c ≤
        h (extend (internal a₀) (read (internal a₀) (pack t₁ z)))) :
    c ≤ testValue obs p₂ h₂ (x.val,t₁) := by
  unfold testValue
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ratio_pos x).ne') (Or.inl (ratio_fin x))).mpr
  rw [mul_comm,ratio_eq]
  apply rec₁.2.2
  rintro ⟨p,z⟩ e
  have u : times p = t₁ := congrArg Prod.fst e
  subst t₁
  have t : reads p₂ (obs.paths x) (times p) (boxScaleP0 n v) (points p z) :=
    (Restriction.identify (α:=a₀.turn) (use:=p₂.use) (root:=a₀.origin) (s:=boxScaleP0 n v) (y₁:=points p z) r₁ (obs.initial x)).mp e
  exact l _ t

include rec₁ in
lemma majorant (occ : ∀ P t, ask₁ P t → ∃ x : X₀, obs.paths x = P) :
    Restriction.Majorant F w cal₀ A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o
      p₂.u a₀.F a₀.S a₀.turn a₀.origin p₂.use L₁ ask₁ (testValue obs p₂ h₂) (internal a₀) h₂ := by
  intro p z q e P hn hc d₀ a
  obtain ⟨x,rfl⟩ := occ _ _ a
  have c := (Restriction.identify d₀.real (obs.initial x)).mpr d₀.rel
  have t : h₂ (q,z) = h₂ (observe p₂ (x.val,times q)) := rec₁.2.1 _ _ c
  rw [testValue,obs.initial,ENNReal.rpow_one,rec₁.1 p z q e,t]
  rw [←ratio_eq (obs:=obs) (a₀:=a₀) x]
  exact (ENNReal.mul_div_cancel (ratio_pos x).ne' (ratio_fin x)).le

end
end CoulombR12.Seeds
