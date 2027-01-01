import CoulombR12.Draws.Product

/-! One reference measure for all cases, including the block atoms and the conditioning fallback. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Draws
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
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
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
    {a₀ : Ticket w g H}

open TreeVolume (project)
open FirstEquality (forget project_core project_meas)
open Chords (clock)
open scoped CoulombR12.Volume
variable {E : Set (State n × Pins.Times n)} {R : Set (State n × Times q₀)}
    {z₁ : State n} {V : Set (Pins.Times n)}


def mix : Measure ℝ := volume + Measure.dirac 0
instance : SigmaFinite mix := by unfold mix; infer_instance
def reference (n : ℕ) := Measure.pi fun _ : Sym2 (Fin n) => mix
instance (n : ℕ) : SigmaFinite (reference n) := by unfold reference; infer_instance

lemma physical (h : Physical P) (u : P.t₁ ≤ 1) (B : VlasovBackground) (A : Graph.Settings)
    (e : LocalEdge P) : Dates.physical B A e ≪ mix := by
  have l : Dates.physical B A e ≪ volume := by
    change P.pulseWeightMeasure e.left e.right B.T A.Tbar A.A ≪ volume
    rw [← Volume.time_measure h u B A.Tbar A.A (τ:=fun _ => P.t₁) rfl]
    exact withDensity_absolutelyContinuous _ _
  exact l.add_right _

lemma zero : Measure.dirac 0 ≪ mix := Measure.AbsolutelyContinuous.rfl.add_right' _

lemma fresh (h : Physical P) (u : P.t₁ ≤ 1) (B : VlasovBackground) (A : Graph.Settings)
    (w : Coordinates.Range) (i : ℕ) (M : ℝ) (e : LocalEdge P) :
    Dates.fresh B A w i M e ≪ mix := by
  have p := physical h u B A e
  unfold Dates.fresh
  split
  · apply Measure.AbsolutelyContinuous.smul_left
    split
    · exact zero
    unfold timeLaw29
    split
    · exact zero
    unfold ProbabilityTheory.cond
    exact (Measure.absolutelyContinuous_restrict.trans p).smul_left _
  next off =>
    rw [Graph.law,ite_eq_right off]
    exact (Measure.absolutelyContinuous_restrict.trans p).smul_left _

lemma time_ac (h : Physical P) (s : Graph.Setup P) (u : P.t₁ ≤ 1) (B : VlasovBackground)
    (A : Graph.Settings) (w : Coordinates.Range) (i : ℕ) (M : ℝ) (H : Full n)
    (f : Sym2 (Fin n) → LocalEdge P) :
    Pins.timeProduct (clock B A w i M f) H ≪ reference n := by
  have : ∀ j, IsFiniteMeasure (clock B A w i M f j) := Chords.clock_finite s B A w i M f
  apply dominated
  intro e
  unfold Pins.along
  split
  · exact fresh h u B A w i M _
  exact zero

def covers (q : Branch H) (E : Set (State n × Pins.Times n))
    (R : Set (State n × Times q)) (y : State n) :=
  ∀ᵐ t ∂reference n, (y,t) ∈ E → (y,project q t) ∈ R

theorem select (B : VlasovBackground) (q : Branch H) (m : MeasurableSet E) :
    ∃ R, MeasurableSet R ∧ R ⊆ forget q '' E ∧
      ∀ᵐ y ∂Volume.iid B (Fin n), covers q E R y := by
  have : BorelSpace (State n × Pins.Times n) := Prod.borelSpace
  have : BorelSpace (State n × Times q) := Prod.borelSpace
  have h : Measurable (forget q) := measurable_fst.prodMk ((project_meas q).comp measurable_snd)
  obtain ⟨R,t,l,a⟩ := project_core ((Volume.iid B (Fin n)).prod (reference n)) m h
  exact ⟨R,t,l,Measure.ae_ae_of_ae_prod a⟩

end
end CoulombR12.Draws
