import CoulombR12.Returns.Selected
import CoulombR12.PairCost.Data

/-! Choose all eventual estimates before the observation, including the two endpoint budget. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairCost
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
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open PairStage (debt)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    (par : Integrals.Parameters F S w A c d₁ D₁ m M₀ G₂)
    (inp : Seeds.Inputs F w cal A Λ d ε D Z β v η k b)
    (hw : Returns.Admissible W F.toDensity)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (ranked : Ranks.Enough r) (cheap : Seeds.affordable w v) (slack : ε < 9*θ)
    (dp : 0 < D) (fine : Initial.fineMark A.ψ)
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (info₀ : Info obs cal d M ε v η μ₀ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (growth : Seeds.Growth w D Z β η k n)

variable (req : Terms w A Λ θ v η τ d) (bd : Bounds F S w cal A M τ v (lim w.g k η) n)
    (enough : 1 ≤ b)

include hw inp req in
lemma bounds (N : ℕ) (mp : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, Bounds F S w cal A M τ v N n := by
  have tp := req.tree.tp
  have std := inp.std
  have cp : 0 < cell σ F.base.L0 := (cell_spec F.base.hT F.base.hL0).1
  obtain ⟨D₀,cut⟩ := CutTest.budget F S w A N hw.returns tp
  filter_upwards [PeakTree.data req.tree F S cal hw mp std.reg.bar req.force,
    MarkedCost.bounds F S cal req.marked hw.returns std.mark mp std.reg.bar req.force,
    LowTree.payment F w cal tp,MidTree.prepare F S w cal A M hw.returns tp req.force,
    DoubleVisit.cheap F tp req.small,
    PinRate.budget F S w A hw.returns (half_pos cp) (DoubleVisit.cap_pos F w) tp,
    RootLaw.affordable F N tp,OtherLarge.smallness req.tree req.cycle F.base,
    OtherBudget.economy w cal A,cut,
    Returns.Subpower.const (2*(CoreEstimate.range F.base w.β*cal.Cq)) τ tp,
    CutCorner.fee F w N,LoneTree.small req.tree F.base,SlowTree.slow w cal A,PairFlight.lag F]
    with n q r u g p s t e f c₁ c₂ y a b l
  exact ⟨q,r,u,g,p,s,t,e,f,⟨D₀,c₁⟩,c₂,y,a,b,l⟩

include req in
lemma numeric : τ ≤ A.ψ/40 ∧ A.ψ/20 ≤ μ₁ ∧ A.ψ/20 ≤ α₀ := by
  have h := req.tree.small
  unfold PeakTree.gap at h
  have j := req.cycle.cap
  unfold Cuts.exponent at j
  have p := A.pp
  exact ⟨by linarith,by linarith,by linarith [HardTree.scales.2.1]⟩

end
end CoulombR12.PairCost
