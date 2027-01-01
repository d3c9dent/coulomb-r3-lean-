import CoulombR12.PairStage.Entry

/-! Choose the single seed, then select one admissible test for every compatible route. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairStage
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)
open ChordSection (Info zone)
open Admission (witnesses extract Eligible)
open Selection (decode)
open TreeVolume (project pack)
variable {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁} {h : Anchor.Mount a₀}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ δ μ₁)
    (z : Lone obs ε η δ μ₁ k a₀ x₁ h.slot.val)
    (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η μ₁ k (b+1) h)

open Allocation (Collection Members)
open Coordinates.Range (Mode)
variable {B₀ : ℝ≥0∞} (off : Offers obs d M ε θ v η C k b B₀)
    (growth : Seeds.Growth w D Z β η k n)
    (lg : Log cal A n γ) (g : γ ≤ A.ψ/40) (sm : A.ψ/20 ≤ α₀)
    (zp : 0 ≤ A.ζ)

include pay growth lg g sm zp in
theorem choose (hit : obs.pair x₁) :
    ∃ (e : LocalEdge (obs.paths x₁)) (I J : Full n),
      Stage F w A Λ β η k obs.hn (obs.hc x₁) e I J ∧ I.Connected := by
  obtain ⟨e,y⟩ := hit
  have p := obs.first x₁
  have a := pay.opt.prep
  have c : Pays F A obs.hn (obs.hc x₁) e (A.ψ/20) :=
    pays (pay.survey.post x₁).1 lg g y
  obtain ⟨I,u,i⟩ := seed p k (by linarith [A.pp]) (sm.trans (by norm_num [α₀])) c
  obtain ⟨J,j⟩ := growth ⟨p.setup.toSetup,⟨p.pos.le,le_rfl⟩,(p.endpoint a.delta a.term).1⟩
    zp _ u
  exact ⟨e,I,J,⟨y,i,c,j⟩,u.1⟩

def sizes (_ : Full n) := 1
def Cat (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (d M ε θ v η C : ℝ) (k b : ℕ) (B₀ : ℝ≥0∞)
    (G : Collection w (sizes (n:=n))) :=
  ∀ j, Issued obs M ε Z v C θ η k b B₀ (G j) ∧ (G j).Nonempty ∧
    ∀ z : Entry obs ε η k j.1.2, z.done d M v b (G j)

variable {G : Collection w (sizes (n:=n))} (cat : Cat obs d M ε θ v η C k b B₀ G)
include cat in
theorem focus (x : X) :
    ∃ g, Members G g ∧ ∀ (j : Specification.Cases w n sizes) (z : Entry obs ε η k j.1.2),
      z.x = x → (g j).Captures obs d M v k b x 1 := by
  have pick (j : Specification.Cases w n sizes) :
      ∃ u ∈ G j, ∀ z : Entry obs ε η k j.1.2, z.x = x → u.Captures obs d M v k b x 1 := by
    by_cases h : ∃ z : Entry obs ε η k j.1.2, z.x = x
    · obtain ⟨z,rfl⟩ := h
      obtain ⟨u,a,t⟩ := (cat j).2.2 z
      exact ⟨u,a,fun _ _ => t⟩
    obtain ⟨u,m⟩ := (cat j).2.1
    exact ⟨u,m,fun z e => (h ⟨z,e⟩).elim⟩
  choose g m p using pick
  exact ⟨g,m,p⟩

end
end CoulombR12.PairStage
