import CoulombR12.LowTree.Alarm

/-! Convert the pointwise pin constraint and two peak heights into bounds on physical separations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LowTree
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
open PeakTree (Core Terms gap Index level)
variable (terms : Terms w A θ η τ) (core : Core F S w cal A M τ n)
    (reg : Dates.Ready cal A w.p Λ d M P) (off : ¬Marks.marked F.base A.ψ e)
    (iso : Isolated F.base e A.ε)
    (alarm : Marks.noMark e σ A.Tbar A.A A.ψ (cell σ F.base.L0) P.t₁)
    (low : primary e ≤ P.N^(101*τ))

open Marks (raw)
variable {p R Q₀ l₀ : ℝ}

lemma raise (nn : 1 ≤ N) (qp : 0 < q) (x : ρ ≤ ν) (l : q ≤ Q₀) :
    wide N ρ Q₀ ≤ wide N ν q := by
  have np := zero_lt_one.trans_le nn
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr qp)
    (Real.sqrt_le_sqrt l)) (Real.rpow_le_rpow_of_exponent_le nn x)
    (by positivity) (Marks.radius_pos np qp).le

lemma rebate (nn : 1 ≤ N) (qp : 0 < q)
    (h : q ≤ N^(-γ)) (l : 2*ρ-γ ≤ 2*ν) : raw N ρ ≤ wide N ν q := by
  have np := zero_lt_one.trans_le nn
  apply le_of_sq_le_sq _ (Marks.wide_pos np qp).le
  rw [Initial.wide_sq np qp,le_div_iff₀ qp]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [Marks.raw,←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
  apply Real.rpow_le_rpow_of_exponent_le nn
  push_cast;linarith

lemma by_height (nn : 1 ≤ N) (qp : 0 < q) (rp : 0 < R)
    (d : N^(-2*ν) ≤ (N*R^2*q)⁻¹) : R ≤ wide N ν q := by
  have np := zero_lt_one.trans_le nn
  apply le_of_sq_le_sq _ (Marks.wide_pos np qp).le
  rw [Initial.wide_sq np qp,le_div_iff₀ qp]
  have a := (le_inv_comm₀ (by positivity) (by positivity)).mp d
  rw [←Real.rpow_neg np.le,show -(-2*ν) = 2*ν by ring] at a
  rw [Real.rpow_add np,Real.rpow_neg_one,←div_eq_inv_mul,le_div_iff₀ np]
  exact le_trans (by apply le_of_eq;ring) a

lemma by_point (nn : 1 ≤ N) (qp : 0 < q) (rp : 0 < R)
    (cp : 0 < C) (fee : C ≤ N^τ) (sp : q/C ≤ s) (lp : 0 < l₀)
    (wt : N^ξ ≤ q*l₀) (a : R*s ≤ N^(-1/2+d) * l₀^(-1/2:ℝ))
    (x : 2*(d+τ)-ξ ≤ 2*ν) : R ≤ wide N ν q := by
  have np := zero_lt_one.trans_le nn
  have b : R*q ≤ N^(-1/2+d+τ)*l₀^(-1/2:ℝ) := by
    rw [Real.rpow_add np (-1/2+d),mul_right_comm]
    exact ((mul_le_mul_of_nonneg_left ((div_le_iff₀ cp).mp sp) rp.le).trans_eq
      (mul_assoc _ _ _).symm).trans (mul_le_mul a fee cp.le (by positivity))
  apply le_of_sq_le_sq _ (Marks.wide_pos np qp).le
  rw [Initial.wide_sq np qp,le_div_iff₀ qp]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np ξ)
  refine (mul_le_mul_of_nonneg_left wt (by positivity : 0 ≤ R^2*q)).trans ?_
  rw [show R^2*q*(q*l₀) = (R*q)^2*l₀ by ring]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 2) lp.le).trans ?_
  rw [mul_pow,←Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast lp.le,
    mul_assoc,mul_comm (l₀^_),←Real.rpow_add np]
  norm_num
  rw [Real.rpow_neg_one,mul_inv_cancel₀ lp.ne',mul_one]
  apply Real.rpow_le_rpow_of_exponent_le nn
  linarith

lemma inflate (np : 0 < N) (q ξ τ : ℝ) : wide N (ξ+τ) q = N^τ * wide N ξ q := by
  unfold wide
  rw [Real.rpow_add np];ring

end
end CoulombR12.LowTree
