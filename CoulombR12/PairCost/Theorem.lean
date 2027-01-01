import CoulombR12.Returns.Selected
import CoulombR12.PairCost.Information

/-! Uniform charge for the first alarm on a marked or repeatedly visited pair. -/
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

include par inp hw safe ranked cheap slack dp enough req in
theorem proposition_pairtests :
    Monitor.Charge F w A D Z Λ (monitor F S c d₁ D₁ m) β (launch F S G₂ J₅) Observation.pair := by
  refine Allocation.charge_test inp par safe req.vp cheap req.tp slack ?_ ranked
  filter_upwards [eventually_ge_atTop (1:ℝ)] with M mp
  have mp₁ := zero_le_one.trans mp
  let N := lim w.g k η
  have z := FullMark.prices w cal 2 S hw.returns inp.std.tight mp₁ req.vp.le req.tree.tp
  filter_upwards [inp.prep M mp] with C prep
  refine ⟨1,IntervalBook.budget (bill F w A Λ k η τ),0,0,zero_lt_one,IntervalBook.budget_nn _,?_⟩
  have sc : 3*μ₀ ≤ 1/10000 := by norm_num [μ₀,Tree.d₀,Fan.η]
  filter_upwards [prep 2 (by norm_num) 1 le_rfl,safe,z,
    bounds inp hw req N mp₁,AnchorMeasure.boxes F w Z k (b+1) scales.2.1,
    information (J₅:=J₅) par inp dp req M C le_rfl IntervalChord.scale.2,
    information (J₅:=J₅) par inp dp req M C CornerLaw.scales₀.1 sc]
    with n pr use₀ prices bd box ready ready₀ X obs _ panel growth
  have term : Graph.Terminal w D Z n := panel.opt.prep.term
  have rd : Ready F w cal A Λ d M ε D Z v 2 k (b+1) n (J₅ n ∩ Initial.inner F S n) :=
    (pr term _ (VelocityCost.intersect use₀ _)).ready
  exact sufficient inp panel (ready obs panel rd) (ready₀ obs panel rd) (prices _ inter_subset_right)
    box growth req bd enough

end
end CoulombR12.PairCost
