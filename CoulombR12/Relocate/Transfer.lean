import CoulombR12.Relocate.Move

/-! Cancel the original mass exactly and bound the new integrand after integrating away the old clock. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Relocate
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

open VelocityVolume (area)
open VelocityTest (keptSet)
open Admission (eligible domain_known ready request shift emptyBound)
open CoulombR3.Section2.Background
open Returns Exceptional
attribute [local irreducible] Density.move
variable {τ C₁ : ℝ} {i₀ j₀ u₀ : Fin n} {y₀ z₂ : H.verts}
    {l₀ l₁ : Ed a₀.q}
open Seeds (invFactor treeLaw clocks raw)
open WindowTest (renew moved moved_bound)
variable {μ : Sym2 (Fin n) → Measure ℝ} {y₁ : State n} {u : Test a₀}
    {J₂' : Set ℝ} {m : MeasurableSet T₁}

theorem probability (sch : Dates.Schedule cal A w.p d M P) :
    IsProbabilityMeasure (probabilities a₀.q (clocks w B A M a₀ hn hc)) := by
  let μ := clocks w B A M a₀ hn hc
  let ν (j : FirstEquality.Rest (label a₀.q)) := Pins.along H μ j.val
  have f : ∀ j, IsFiniteMeasure (μ j) := Chords.clock_finite sch.setup B A w a₀.i M _
  have p (j : FirstEquality.Rest (label a₀.q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa only [ν,Pins.along,z,↓reduceIte,μ] using Seeds.clocks_pos (hn:=hn) (hc:=hc) sch a₀ j.val
    simp [ν,Pins.along,z]
  have f₁ : ∀ j, IsFiniteMeasure (ν j) := fun j => by unfold ν;infer_instance
  have f₂ : ∀ j, IsProbabilityMeasure (Specification.probability (ν j)) :=
    fun j => Specification.normalized (p j)
  have f₃ : IsProbabilityMeasure (probabilities a₀.q μ) := by
    change IsProbabilityMeasure (Measure.pi (fun j => Specification.probability (ν j)))
    infer_instance
  exact f₃

/-- The charged edge is first disintegrated on its original domain, keeping
the positive old sections. The new time then enters the physical test. -/
theorem transfer (sch : Dates.Schedule cal₀ A w.p d M P)
    (j : Ed a₀.q) (me : MeasurableSet J₂') (mt : MeasurableSet T₀)
    (le : B₀ ≤ clocks w F.base A M a₀ hn hc (label a₀.q j) J₂' * K₂)
    (incl : ∀ t : Pins.Times n, t (label a₀.q j) ∈ J₂' →
      Past (clocks w F.base A M a₀ hn hc) (label a₀.q j) t T₀ → (y₁,t) ∈ u.event)
    (live : ∀ t, (y₁,t) ∈ u.event → Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode
        u.side (project a₀.q t) (u.seat.u (project a₀.q t)) a₀.F a₀.S P)
    (bound : ∀ t : Pins.Times n, t (label a₀.q j) ∈ J₂' →
      Past (clocks w F.base A M a₀ hn hc) (label a₀.q j) t T₀ →
      ∀ L : Volume.Shell a₀.q, Volume.OnShell L a₀.F hn hc →
      ∀ z, Seeds.reads u.seat P (project a₀.q t) (boxScaleP0 n v) z →
        Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc *
          (K₂ * clocks w F.base A M a₀ hn hc (label a₀.q j) univ) ≤
          u.upper L (Seeds.extend (internal a₀) (read (internal a₀) (pack (project a₀.q t) z)))) :
    u.Transfer F.base A M v hn hc y₁ T₀ B₀ := by
  let μ := clocks w F.base A M a₀ hn hc
  have fin : ∀ i, IsFiniteMeasure (μ i) := Chords.clock_finite sch.setup _ _ _ _ _ _
  have pro : IsProbabilityMeasure (probabilities a₀.q μ) := probability sch
  let K := invFactor w F.base A a₀ hn hc
  have ls : K * min B₀ 1 ≤ μ (label a₀.q j) J₂' * (K * K₂) := by
    rw [mul_left_comm (μ _ _) K]
    exact mul_le_mul_right ((min_le_left ..).trans le) _
  refine ⟨_,moved j me mt ls,?_⟩
  intro t p
  refine ⟨support mt p incl,?_⟩
  obtain ⟨r,m⟩ : ∃ y, renew μ (label a₀.q j) J₂' (T₀.indicator (fun _ => K*K₂))
      (stitch a₀.q (t,y)) ≠ 0 := by
    by_contra! no
    unfold μ at no
    exact p (by simp [Specification.average,no])
  obtain ⟨v₁,s⟩ := moved_past mt m
  have a := live _ (incl _ v₁ s)
  have d := bound _ v₁ s
  rw [Specification.project_stitch] at d a
  intro L s z h
  refine (mul_le_mul_right (moved_bound j t) _).trans ?_
  rw [mul_assoc K,←mul_assoc (totalPrice ..) K]
  unfold K invFactor internal
  rw [Restriction.cancel a]
  exact d L s z h

end
end CoulombR12.Relocate
