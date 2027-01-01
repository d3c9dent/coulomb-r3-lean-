import CoulombR12.LaunchCost.Trigger

/-! Choose the tested root in the seed before considering any compatible ordered extension. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchCost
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
     {q₀ : Branch H}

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
variable  {D₂ : Finset (Ed q₀)}
    {ν : Ed q₀ → Measure RoughPin}
    {p₀ p₁ : Ed q₀ → RoughPin} {z : PhasePoint}
    {X₁ X₂ : Config (Ed q₀)}

open FirstEquality (fixed_edge)
open Specification (Seat)
variable {p₂ : Seat a₀} 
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
open Flight (Fails Light cost gap endpoint little Billed tolerance)
open Monitor (h₀)
open LaunchTest (fine coarse)
open Admission (Result Active Reaches domain)
open FirstEquality (power power_plus power_le fixed_label)
variable {i₀ j₀ : Fin n} {χ : ℝ} {E₁ : Set PhasePoint} {c c₁ : ℝ}
    {j₂ : Ed a₀.q} {m : ℕ}
attribute [local irreducible] Density.move

variable {t₂ : Option (Fin m)} {e : Sym2 (Fin n)} {u : Test a₀}
    {sizes : Full n → ℕ} {G : Seeds.Book w sizes} {idx : Fin (sizes H)}
    {idx₁ : ℕ}

lemma identify (p : a₀.mode = .specified J₄ ξ₀ none) :
    a₀.cut = none ∧ a₀.ξ.val = ξ₀.val := by
  have q := congrArg (fun m : Mode H => match m with
      | .plain => true
      | .specified _ _ v => v.isNone) p
  have z : a₀.cut.isNone = true := q
  exact ⟨Option.isNone_iff_eq_none.mp z,
    congrArg (fun m : Mode H => match m with
      | .plain => a₀.ξ.val
      | .specified _ y _ => y.val) p⟩

variable (fr : Frame F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v C θ η c c₁ k b m₁ r M₀ J₁ obs)
include fr

lemma captured (cut : a₀.cut = none)
    (gr : Seeds.Grown w F.base A β η k (labels obs.hn (obs.hc x₁)) I₀ (graphOf a₀))
    (tr : Flight.Tree F A (labels obs.hn (obs.hc x₁)) a₀.ξ.val.val (index t₂) I₀ e)
    (h : occurs obs x₁ a₀.ξ.val.val t₂)
    (member : H ∈ Seeds.pool w F.base A ε D Z obs.hn (labels obs.hn (obs.hc x₁)) (graphOf a₀))
    (co : Compatible w F.base A β k obs.hn (obs.hc x₁) a₀)
    (gp : Extraction.Gap F.base A w (labels obs.hn (obs.hc x₁)) H a₀.i)
    (p : Paid obs cal₀ d M ε θ v η c c₁ k b a₀ t₂ u) :
    u.Captures obs d M v k b x₁ 1 := by
  obtain ⟨m,r⟩ := qualify fr cut co gr tr h
  have z := gr.done.2.2.2.2.1
  exact p.2.2 _ ⟨co.proper,cut,z⟩
    ⟨member,⟨gr.done.2.2.2.1,z,gr.done.2.1⟩,gp,co.res,co.dist,co.main⟩ m r

theorem covers (gr : Seeds.Grown w F.base A β η k (labels obs.hn (obs.hc x₁)) I₀ D₀)
    (tr : Flight.Tree F A (labels obs.hn (obs.hc x₁)) i₀ (index t₂) I₀ e)
    (h : occurs obs x₁ i₀ t₂)
    (p : ∀ a₀ : Specification.Route w H, Paid obs cal₀ d M ε θ v η c c₁ k b a₀ t₂
      (G ⟨⟨H,a₀⟩,idx⟩)) :
    G.Covers obs cal₀ d M ε v k b x₁ D₀ H idx 1 := by
  intro member
  have sub := (Seeds.mem member).1
  have i : i₀ ∈ D₀.verts := gr.done.2.2.1.1 tr.vertex
  let ξ : (D₀.comap H.hom).verts := ⟨⟨i₀,sub.1 i⟩,i⟩
  refine ⟨ξ,none,by intro _ e; contradiction,?_⟩
  intro a₀ m co _ gp
  have eq : graphOf a₀ = D₀ := by rw [graphOf,(Mode.specified.inj m).1,Specification.within sub]
  have z : a₀.ξ.val.val = i₀ := congrArg Subtype.val (identify m).2
  exact captured fr (identify m).1 (eq.symm ▸ gr) (z.symm ▸ tr) (z.symm ▸ h)
    (eq.symm ▸ member) co gp (p _)

end
end CoulombR12.LaunchCost
