import CoulombR12.Returns.Selected
import CoulombR12.PairCost.Bounds

/-! All marked, unmarked, tree and cyclic pair alternatives on a fixed observation. -/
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

def bill (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ)
    (k : ℕ) (η τ : ℝ) :=
  IntervalChord.budget w F.base A k η + (MarkedCost.bill w F A Λ k η +
    PairCycles.total w F A k η τ) + PairStage.amount w F.base A k η

lemma finite (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ)
    (k : ℕ) (η τ : ℝ) : bill F w A Λ k η τ ≠ ⊤ := by
  unfold bill
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨IntervalChord.finite w F.base A k η,ENNReal.add_ne_top.mpr
      ⟨MarkedCost.finite w F A Λ k η,PairCycles.total_finite w F A k η τ⟩⟩,
    PairStage.finite w F.base A k η⟩

include req bd pay info info₀ price box enough in
theorem offers :
    PairStage.Offers obs d M ε θ v η C k b (bill F w A Λ k η τ) := by
  obtain ⟨_,cut⟩ := bd.cut
  obtain ⟨p,q,s⟩ := numeric req
  have h : OtherEdge.NoMark obs d M ε θ v η C k b (PairCycles.total w F A k η τ) :=
    PairCycles.no_mark info pay enough req.tree bd.core bd.fee req.step req.cycle
    bd.middle bd.cash bd.rates info₀ bd.grow bd.small cut bd.cap bd.corner bd.slow
    bd.lone bd.trSl bd.lag
  have y : PairStage.Remains obs d M ε θ v η C k b (IntervalChord.budget w F.base A k η +
      (MarkedCost.bill w F A Λ k η + PairCycles.total w F A k η τ)) :=
    OtherEdge.reduce pay info price box req.vp.le bd.core.plain.conv p q bd.lag
    req.fee (MarkedCost.self_test info pay req.marked bd.marked) h
  intro H a₀
  exact PairStage.offers req.tree.ep req.tree.caps req.cycle.tiny pay info price box req.vp.le
    s req.cycle.level req.fee y a₀

include req bd pay info info₀ price box enough growth inp in
theorem sufficient :
    Allocation.Suffices obs cal d M ε θ v η C k b 1
      (IntervalBook.budget (bill F w A Λ k η τ)) 0 0 (Subtype.val '' {x | obs.pair x}) := by
  have y := numeric req
  have zp : 0 ≤ A.ζ := by linarith [inp.std.reg.power,A.pp]
  exact PairStage.sufficient pay growth bd.core.plain.conv y.1 y.2.2 zp
    (offers pay info info₀ price box req bd enough) (finite F w A Λ k η τ)

end
end CoulombR12.PairCost
