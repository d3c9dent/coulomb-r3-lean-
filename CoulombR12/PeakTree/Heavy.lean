import CoulombR12.PeakTree.Product

/-! Close-to-linear weight forces a large speed and peak by the deflection bound, uniformly over the original interval. -/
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

include core reg iso in
lemma ceiling_bound : primary e ≤ P.N^(1+τ) := by
  have p := PlainTest.upper reg core.plain.fee.theta iso
  have u : e.initialScale ≤ 1 := min_le_left ..
  have n := P.hN
  rw [Real.rpow_add n,Real.rpow_one,mul_comm]
  exact p.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right n.le
    (pow_le_one₀ (reg.setup.pos _).le u)) (by positivity))

include core reg iso in
theorem heavy (paid : P.N^(ceiling τ) ≤ Marks.weight e σ A.Tbar A.A) :
    P.N^(-4*τ) ≤ e.initialScale ∧ P.N^(1-11*τ) ≤ primary e := by
  have np := P.hN
  have nn : 1 ≤ P.N := by linarith [reg.setup.n₃]
  have qp := reg.setup.pos e
  have l := (mul_le_mul_of_nonneg_left paid qp.le).trans (CrudeMark.upper_mass reg core.major iso)
  have h := l.trans (mul_le_mul_of_nonneg_left (PlainTest.upper reg core.plain.fee.theta iso)
    (Real.rpow_pos_of_pos np τ).le)
  have v : P.N^(-4*τ) ≤ e.initialScale := by
    apply le_of_sq_le_sq _ qp.le
    apply le_of_mul_le_mul_left _ (mul_pos qp
      (mul_pos (mul_pos (Real.rpow_pos_of_pos np τ) (Real.rpow_pos_of_pos np τ)) np))
    have eq : P.N^τ * P.N^τ * P.N * (P.N^(-4*τ))^2 = P.N^(ceiling τ) := by
      rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
      conv_lhs => arg 1; arg 2; rw [←Real.rpow_one P.N]
      rw [←Real.rpow_add np,←Real.rpow_add np]
      unfold ceiling;push_cast;ring_nf
    rw [mul_assoc e.initialScale _ ((P.N^(-4*τ))^2),eq]
    exact h.trans_eq (by ring)
  refine ⟨v,?_⟩
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np τ)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right v (Real.rpow_pos_of_pos np _).le).trans l)
  rw [←Real.rpow_add np,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le nn
  unfold ceiling;linarith

end
end CoulombR12.PeakTree
