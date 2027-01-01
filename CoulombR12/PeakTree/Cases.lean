import CoulombR12.PeakTree.Heavy

/-! Use the same normalized secondary threshold for all three tests. The exceptional case uses the absolute height ceiling. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PeakTree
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

open PairStage (Entry Captured Lone)
open OtherEdge (AtMark)
open VelocityTest (keptSet)
open Flight (adjusted_pos)
open FirstEquality (mem_label)
open TreeVolume (project pack)
open Marks (wide)
open ForceGap (price)
open PairTree (amount)
open CoulombR3.Section2.Background
variable {N q q₀ B₁ ξ : ℝ}
    (z : Entry obs ε η k a₀) (atM : AtMark z j)
    (out : ¬paired a₀.q j)
    (info : ChordSection.Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (bills : ForceGap.Uniform F w A τ n)
    {t₁ : Pins.Times n}
    (ht : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H a₀.free)
    (sh : Volume.OnShell L a₀.F obs.hn (obs.hc z.x))


open Dates (middle Valid admitted band centred)
open Specification (Route)
variable {B : VlasovBackground} {E : Finset (Sym2 (Fin n))} {i₀ : Sym2 (Fin n)}
    {f₀ : Sym2 (Fin n) → LocalEdge P}
    (empty : marks a₀ = ∅) (mj : j ∈ internal a₀)
    (rk : graphNullity (graphOf a₀).coe = 0) (main : label a₀.q j = name z.e)
open CentralDate (single clear plain)
open TreeVolume (Config pre)
open Admission (Eligible domain)
open PairTree (bill bill_meas)
open Restriction (localCost)
open JumpSeat (trial)
variable {K : ℝ≥0∞} {μ : ℝ} {mask : X → Prop}
    {bins : Set (PhasePoint × RoughPin)} (me : MeasurableSet bins)
    {u : MeasurableSet (domain obs d M ε η k (b+1) a₀ mask)}
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (ticket : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x)
      H (single F A a₀ obs.hn (obs.hc z.x) j))
    (rel : Seeds.reads (IntervalTree.seat a₀ (pin (project a₀.q t₁ j)))
      (obs.paths z.x) (project a₀.q t₁) (boxScaleP0 n v) y₁)
open PlainJump (Frame Event)
open PlainPrice (Bounds Good)
open PlainTree (Fits Hit debit)

open CrudeMark (large Major)
open FirstEquality (power_zero)
open PlainJump (ceiling)
variable {h ν α : ℝ} (vp : 0 ≤ v) (enough : 1 ≤ b)

variable (terms : Terms w A θ η τ) (core : Core F S w cal A M τ n)
    (reg : Dates.Ready cal A w.p Λ d M P) (off : ¬Marks.marked F.base A.ψ e)
    (iso : Isolated F.base e A.ε)
    (alarm : Marks.noMark e σ A.Tbar A.A A.ψ (cell σ F.base.L0) P.t₁)
    (low : Marks.low e σ A.Tbar A.A (δ+2*τ)) (dn : 0 ≤ δ)
    (one : 1 ≤ primary e) (high : P.N^ξ ≤ primary e) (top : primary e ≤ P.N^(ξ+τ))

def normal (τ ξ δ : ℝ) := (ξ+δ-40*τ)/2
def rare (A : Graph.Settings) (τ : ℝ) := (1+51*τ-gap A)/2

lemma lower_second (nn : 1 ≤ N) (hp : 0 < q)
    (prod : N^δ ≤ q*h) (top : q ≤ N^ξ) (v : ξ-2*ν ≤ δ) :
    N^(-2*ν) ≤ h := by
  apply le_of_mul_le_mul_left _ hp
  refine (mul_le_mul_of_nonneg_right top
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le nn) _).le).trans ?_
  rw [←Real.rpow_add (zero_lt_one.trans_le nn)]
  exact (Real.rpow_le_rpow_of_exponent_le nn (by linarith)).trans prod

include terms core reg iso alarm low dn high top in
lemma regular (lo : 100*τ ≤ ξ) :
    Event F.base A τ ξ (δ+2*τ) (normal τ ξ δ) (normal τ ξ δ+τ) e := by
  have nn : 1 ≤ P.N := by linarith [reg.setup.n₃]
  have one := (Real.one_le_rpow nn (by linarith [terms.tp] : 0 ≤ ξ)).trans high
  have p := product terms core reg iso alarm low dn one
  refine ⟨terms.tp,by linarith [terms.tp],by linarith [terms.tp],?_,?_,le_rfl,high,low,
    lower_second nn (zero_lt_one.trans_le one) p top ?_⟩
  all_goals unfold normal;linarith [terms.tp,terms.small]

include terms core reg iso alarm low dn in
lemma exceptional (light : δ ≤ 50*τ) (bill : P.N^(ceiling τ) ≤ Marks.weight e σ A.Tbar A.A) :
    Event F.base A τ (1-11*τ) (52*τ) (rare A τ) (rare A τ+τ) e ∧
      P.N^(-4*τ) ≤ e.initialScale := by
  have nn : 1 ≤ P.N := by linarith [reg.setup.n₃]
  obtain ⟨q,h⟩ := heavy core reg iso bill
  have one := (Real.one_le_rpow nn (by linarith [terms.tiny] : 0 ≤ 1-11*τ)).trans h
  have p := product terms core reg iso alarm low dn one
  have g := ceiling_bound core reg iso
  refine ⟨⟨terms.tp,by linarith [terms.tiny],by linarith [terms.tp],?_,?_,le_rfl,h,?_,
    lower_second nn (zero_lt_one.trans_le one) p g ?_⟩,q⟩
  · unfold rare;linarith [terms.tp,terms.size]
  · unfold rare;linarith [terms.tiny,terms.size]
  · exact fun i a => (low i a).trans (Real.rpow_le_rpow_of_exponent_le nn (by linarith))
  unfold rare;linarith

end
end CoulombR12.PeakTree
