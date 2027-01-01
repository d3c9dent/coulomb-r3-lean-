import CoulombR12.Seeds.Retain

/-! The specified lower sum pays each clipped weight after the adaptive assignment. -/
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
variable {v₁ : Times a₀.q}
    (hit : event obs cal₀ d M ε k b a₀ u S J₂ J₃ L₁ P v₁)
    (opt : Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁)
    (loc : Placed B₁ a₀.q a₀.origin)
open Stamped (taxes)
open Unmarked (back)
open TreeVolume (internal_iff)
open Measured (times)
variable (room : Room w A) (a₁ : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁)
    (off : ∀ j ∉ internal a₀, ¬tagged a₀.F a₀.q j)
    (m₀ : s(x,y) ∈ chords a₀.q) (no : s(x,y) ∉ a₀.J.edgeSet)
open FirstEquality (power power_le power_times power_zero power_plus power_one)
open Ranks (total top)
open Stamped (ordinaryCost stampedCost)
open Volume (laws ceiling payment)
open CoulombR12.Tree (d₀)
open Initial (ud)
open Restriction (factor)
variable {J₀ : ℕ} {c₂ : ℝ≥0∞}
variable (valid : u.Valid obs cal₀ d M ε k b)
    (sub : R ⊆ forget a₀.q '' part obs a₀ S J₂ J₃ L₁ u)
    (rec₁ : recorded (internal a₀) (boxScaleP0 n v) (u.upper L₁) h₂)
    (mr : MeasurableSet R) (mh : Measurable h₂)
    (small : (graphOf a₀).edgeSet.ncard ≤ J₀)

open Specification (Cases)
variable {sizes : Full n → ℕ} {idx : Fin (sizes H)}
variable {G : Book w sizes}
    (panel : Panel F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v C₀ C L₀ η k b m₁ r M₀ J₁ obs)
    (grown : Grown w F.base A β η k (labels obs.hn (obs.hc x₁)) I₀ D₀)
    {ι : Type} {f₁ : Cases w n sizes → ℝ≥0∞}

include panel grown in
theorem collect (assign : ∀ H : Full n, Fin (sizes H) → Option ι) (o₀ : ι)
    (s : ∀ H : Full n, D₀ ≤ H → ∃ idx, assign H idx = some o₀ ∧
      G.Covers obs cal₀ d M ε v k b x₁ D₀ H idx B₀) (f₁ : Cases w n sizes → ℝ≥0∞)
    (paid : ∀ j, (G j).Pays obs M ε v k (lim w.g k η) x₁.val (f₁ j)) :
    min B₀ 1 ≤ ∑ H, Specification.part w assign f₁ o₀ H := by
  let Y := pool w F.base A ε D Z obs.hn (labels obs.hn (obs.hc x₁)) D₀
  let T := fun H => useTimes w F.base A d M Z k b obs.hn (obs.hc x₁) H
  have t : ∀ H ∈ Y, ∃ J : Pins.Request n,
      Dates.Valid F.base A w (labels obs.hn (obs.hc x₁)) H b J ∧
      (MeasurableSet (T H J) → contribution w F.base A ε M obs.hn (obs.hc x₁)
        D₀ H J (T H J) B₀ ≤ Specification.part w assign f₁ o₀ H) := by
    intro H p
    obtain ⟨idx,l,q⟩ := s H (mem p).1
    obtain ⟨a₀,m,c,J,e,g,tr⟩ := retain panel grown p q
    have sz := limit a₀ p panel.opt.prep.ready.regular.data.dp panel.du
    have cost : (graphOf a₀).edgeSet.ncard ≤ lim w.g k η := m.symm ▸ grown.seed.size
    refine ⟨J,g,fun mt => ?_⟩
    have y := paid ⟨⟨H,a₀⟩,idx⟩ x₁ rfl cost sz J (T H J) B₀ c mt e tr
    change contribution _ _ _ _ _ _ _ (graphOf a₀) _ _ _ _ ≤ _ at y
    rw [m] at y
    unfold Specification.part
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a₀))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ idx))
    rw [ite_eq_left l]
    exact y
  choose f hf using t
  let R := fun H => if m : H ∈ Y then f H m else (⟨0,∅,fun _ => univ,∅⟩ : Pins.Request n)
  have e (H) (p : H ∈ Y) : R H = f H p := dite_eq_left p
  have r₀ := panel.survey.post x₁
  have good := (r₀.2.seed D₀ grown.seed).2
  have ok : ∀ H ∈ Y, Dates.Valid F.base A w (labels obs.hn (obs.hc x₁)) H b (R H) :=
    fun H p => (e H p).symm ▸ (hf H p).1
  have mt := (good.2 k b R ok).1
  refine (grown.scaled r₀.1.toSchedule good R ok B₀).trans ?_
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ Y))
  refine Finset.sum_le_sum fun H p => ?_
  rw [e H p]
  exact (hf H p).2 (e H p ▸ mt H p)

end
end CoulombR12.Seeds
