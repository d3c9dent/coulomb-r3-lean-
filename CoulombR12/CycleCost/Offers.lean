import CoulombR12.Returns.Selected
import CoulombR12.CycleCost.Cold

/-! One measurable offer per graph, including graphs discharged by a coarse tree bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleCost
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
open CycleStage (Entry)
open CycleBins (Funds)
open CycleLarge (Policy)
open CycleInvoice (Price)
open CycleCoarse (Cold)
open Interior (overhead)
variable {R Q₁ ξ : ℝ} {D₀ : Set PhasePoint}
    (req : PairCost.Terms w A Λ θ v η τ d)
    (bd : PairCost.Bounds F S w cal A M τ v (lim w.g k η) n)
    (full : lim w.g k η ≤ b)
    (pol : Policy w θ v η τ)
    (pr : Price F w A k η τ n)
    (sm : CyclePeak.Small cal A d τ n)
    (lg : CycleShield.LogBound F w A n)
    (pc : JumpTest.cap cal w ≤ (n:ℝ)^τ)
    (g : Funds F S w A τ R Q₁ ξ v η k n D₀)
    (z : Entry obs cal ε η k a₀)

variable (small : w.α ≤ A.ψ/20) (gp : w.γ < τ/2)
    (short : a ≤ Local.localTime F.toDensity.M/4)

def bill (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (k : ℕ) (η τ : ℝ) :=
  CycleCoarse.total F w A k η (cost F w A k η τ) + PairStage.amount w F.base A k η

include pay info info₀ req bd full pol pr sm lg pc g in
theorem offers :
    CycleStage.Offers obs cal d M ε θ v η C k b
      (CycleCoarse.total F w A k η (cost F w A k η τ)) :=
  CycleCoarse.offers pay info req.tree.caps full pol fun _ z =>
    cold pay info info₀ req bd full pol pr sm lg pc g z

include inp pay info info₀ price box growth req bd full pol pr sm lg pc g small in
theorem sufficient :
    Allocation.Suffices obs cal d M ε θ v η C k b 1
      (IntervalBook.budget (bill F w A k η τ)) 0 0 (Subtype.val '' {x | obs.cycle x}) := by
  have zp : 0 ≤ A.ζ := by linarith [inp.std.reg.power,A.pp]
  exact CycleStage.sufficient pol.ep req.tree.caps req.cycle.tiny pay info price box req.vp.le
    req.fee growth zp small req.cycle.level
    (offers pay info info₀ req bd full pol pr sm lg pc g) (CycleCoarse.finite finite)

end
end CoulombR12.CycleCost
