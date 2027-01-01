import CoulombR12.VelocityCost.Paid
import CoulombR12.Binned.Fixed

/-! One bin and two named vertices suffice simultaneously for all compatible extensions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityCost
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
    {F : FlowData a σ}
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
open FirstEquality (power power_plus power_le)
open Interior (marks overhead)
open Admission (Sources extract origin witnesses Eligible Reaches Active trial valid domain)

open VelocityPath (Wide Controlled radiusAt Smooth)
open VelocityVolume (Shape price ReadyFee bill area)
open VelocityTest (Row countM name)
open Admission (eligible domain_known ready request shift emptyBound)
attribute [local irreducible] Density.move
variable {χ ρ h τ : ℝ} {i₀ j₀ : Fin n} {e f₁ : Sym2 (Fin n)}
    {s : ℕ}


variable (fr : Frame F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v C θ η τ ρ h k b m₁ r M₀ J₁ obs)
    {t₂ : Fin (countM θ)} {u : Test a₀}

variable {e₀ f₀ : LocalEdge (obs.paths x₁)}
    (st : Binned.Stage F w A obs.hn (obs.hc x₁) β η ρ h θ χ k e₀ f₀ I₀ D₀)
open Binned (Stage)


def Event (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (ρ h : ℝ) (x : X₀) :=
  ∃ e f : LocalEdge (obs.paths x), Binned.Pair F w A e f ρ h

include fr in
theorem choose (hit : Event obs ρ h x₁) :
    ∃ (e f : LocalEdge (obs.paths x₁)) (I₀ D₀ : Full n) (t : Fin (countM θ)),
      Stage F w A obs.hn (obs.hc x₁) β η ρ h θ (VelocityTest.level t) k e f I₀ D₀ := by
  obtain ⟨e,f,y⟩ := hit
  have p := obs.first x₁
  have a := fr.pay.opt.prep
  have r := fr.terms
  obtain ⟨I₀,u,i,j,d⟩ := Binned.raw_seed p k r.row y
  obtain ⟨D₀,g⟩ := fr.growth ⟨p.setup.toSetup,⟨p.pos.le,le_rfl⟩,(p.endpoint a.delta a.term).1⟩
    fr.ready.regular.reg.positive.le _ u
  obtain ⟨_,l,b,_,q⟩ := Binned.test_edges p r.row y r.small i j
  have nn : 1 < (n:ℝ) := by have := obs.hn;exact_mod_cast (show 1 < n by omega)
  obtain ⟨t,lw,s,z⟩ := Binned.grid r.pos nn (D:=D₀)
    (f:=Graph.values F.base A (labels obs.hn (obs.hc x₁)))
    ⟨l,SimpleGraph.Subgraph.edgeSet_mono g.done.2.2.1 b,q⟩
  exact ⟨e,f,I₀,D₀,t,y,g,i,j,d,lw,s,z⟩

include fr st in
theorem captured (eq : D₀ = graphOf a₀) (l : a₀.ξ.val.val = e₀.left)
    (r : y.val = e₀.right) (cut : a₀.cut = none)
    (member : H ∈ Seeds.pool w F.base A ε D Z obs.hn (labels obs.hn (obs.hc x₁)) D₀)
    (co : Compatible w F.base A β k obs.hn (obs.hc x₁) a₀)
    (gp : Extraction.Gap F.base A w (labels obs.hn (obs.hc x₁)) H a₀.i)
    (p : Paid obs cal₀ d M ε θ v η χ ρ h k b a₀ y u) :
    u.Captures obs d M v k b x₁ 1 := by
  have f := fr.terms
  have t := obs.first x₁
  obtain ⟨strong,debt,bill,v⟩ := Binned.settle t f.caps f.fresh co cut f.row f.small st eq f.up f.thin
  subst D₀
  have g := st.gr
  have z := g.done.2.2.2.2.1
  have hy : y ∈ a₀.J.verts := by
    obtain ⟨v,a,b⟩ := st.right
    have c : v = y := Subtype.ext (b.trans r.symm)
    rwa [←c]
  have ne : a₀.ξ.val ≠ y := fun a => e₀.property.2.2
    (l.symm.trans ((congrArg Subtype.val a).trans r))
  refine p.2.2 hy ne st.floor _ ⟨co.proper,cut,z⟩
    ⟨member,⟨g.done.2.2.2.1,z,g.done.2.1⟩,gp,co.res,co.dist,co.main⟩ co ?_ bill debt strong
  obtain ⟨bd,ct⟩ := fr.paths x₁
  refine ⟨v.imp_right And.left,?_⟩
  rw [←obs.initial x₁,l,r]
  exact VelocityPath.close fr.sw bd ct f.row.pos (VelocityPath.physical t) st.floor
    obs.hn st.left st.right v

end
end CoulombR12.VelocityCost
