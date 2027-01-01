import CoulombR12.Seeds.Prepare

/-! Choose the common stamp parameter before the late graph settings and resolve the seed cutoff. -/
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

open FirstEquality (power power_le power_one power_times power_plus power_zero power_nn size_tree)
open CoulombR12.Tree (d₀)
open Budget (unit unit_fin unit_real)
open Specification (Cases entryFee encode route_sum)
variable {X₃ K₁ C₂ : ℝ} {J₀ : ℕ} {sizes : Full n → ℕ} {c₂ : ℝ≥0∞} 
    {G : Book w sizes}
open Budget (launch Base Early Late)
variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    {E₂ : ∀ n, State n → Prop}
    {test : ∀ {n : ℕ} {X₀ : Set (State n)},
      Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀ → X₀ → Prop}

theorem early (u : Early F w cal₀ Λ d ε β k) (ep : 0 < η) (eu : η ≤ w.p.nu)
    (bp : 0 < β) (small : w.α < 1/10^7*((w.g:ℝ)+1)^(-4:ℤ)) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → D < selectionCut29 ε →
    5+4/D^2 ≤ w.C → ∀ b : ℕ, ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ (A : Graph.Settings) (v : ℝ), Late F w cal₀ A v → A.A ≤ a₀ → Room w A →
      Inputs F w cal₀ A Λ d ε D Z β v η k b := by
  have es : ε < w.α/10 := by
    linarith [u.tiny.2.2,min_le_left w.α w.σ,w.ha]
  filter_upwards [Budget.early u,growth w ep bp small k,
    Extraction.select w u.gaps (lim w.g k η) u.tiny.1 es u.slots.sizes.1,
    Extraction.levels w u.tiny.1 u.one (lim w.g k η)] with Z p g s l D dp du cut c b
  obtain ⟨a₀,ap,h⟩ := p D dp du cut c (b+1)
  refine ⟨a₀,ap,?_⟩
  intro A v o sm r
  obtain ⟨a,h⟩ := h A v o sm
  exact ⟨a,h,eu,r,g D dp,s D dp cut,l D dp⟩

end
end CoulombR12.Seeds
