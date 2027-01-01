import CoulombR12.ForceGap.Stream

/-! Derive both estimates from the same stopped physical system and the original bulk theorem. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceGap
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

open CoulombR3.Section2.Background
open Passages.Individual (signal g)
open Marks (raw wide)
open Restoration (single one_cont)
variable {N q W₀ ψ Ω C₀ L₀ t₀ : ℝ} {B : VlasovBackground}

open CoulombR3.Section4.Marginal (trial)

def Uniform (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (τ : ℝ) (n : ℕ) :=
  ∀ {B : GroupSystem n} {w₀ : Targets} {D₀ Z : ℝ} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
    Stopped F w A D₀ Z Λ w₀ hn hc x →
    Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
    w.δ' ≤ w.p.deltaStar → Graph.Terminal w D₀ Z n → Control F.base w A τ B

theorem uniform (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (bu : A.Tbar ≤ 1) (g : w.γ < τ) : ∀ᶠ n in atTop, Uniform F w A τ n := by
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof.{0} F.base w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A.A A.ap w.c w.hc
  have p := w.hβ.trans (w.hβγ.trans g)
  filter_upwards [eventually_ge_atTop n₀,
    tendsto_natCast_atTop_atTop.eventually (fraction A p),Marks.margin p g cp.le A.ap]
    with n hn r m P w₀ D₀ Z Λ hn' hc x h l j t
  have e := (h.endpoint j t).2.2
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val P.t₁ P := h.orbit
  obtain ⟨co,groups,rem,_⟩ := ok n hn _ _ _ _ sys l.state l.sep l.probe e.tree e.arms
  rw [← h.setup.size] at r
  have m' : Marks.Margin A.A C w.γ τ P.N n := by rw [h.setup.size];exact m
  exact control (S₀:=trial F.extended n) (o₀:=x.val) (s:=P.t₁)
    ⟨sys,A.ap,A.tp,bu,cp.le,co,groups,fun i U adm t ht => rem i U adm t ht.1 ht.2⟩ r m'

end
end CoulombR12.ForceGap
