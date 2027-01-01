import CoulombR12.PlainTest.Shell

/-! Both physical scales fit the dyadic grid at n squared, whose complete sum costs at most two small exponents. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PlainTest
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
variable {h ν : ℝ} (bd : Bounds F S w cal A M τ n)
    (enough : 1 ≤ b) (vp : 0 ≤ v)
    (qp : 0 < q) (hp : 0 < h)
    (speed : z.e.initialScale ∈ Icc q (2*q)) (high : primary z.e ∈ Icc h (2*h))
    (big : (obs.paths z.x).N^ξ ≤ primary z.e) (peak : 5*τ ≤ ξ)
    (iso : Isolated F.base z.e A.ε)

abbrev Choices (n : ℕ) := BlockCost.Code (n^2)

def count (n : ℕ) (τ : ℝ) := (Fintype.card (Choices n):ℝ≥0∞) ≤ power n (2*τ)

theorem small (tp : 0 < τ) : ∀ᶠ n : ℕ in atTop, count n τ := by
  have a : Tendsto (fun n : ℕ => n^2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_self_pow (by norm_num) _) tendsto_id
  filter_upwards [a.eventually (BlockCost.count tp)] with n h
  change (Fintype.card (Choices n):ℝ≥0∞) ≤ power (n^2) τ at h
  unfold count
  unfold FirstEquality.power
  rw [FirstEquality.power,Nat.cast_pow,←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)] at h
  push_cast at h
  exact h

lemma sum (np : 0 < (n:ℝ)) (L₀ : ℝ≥0∞) (l : count n τ) :
    ∑ _ : Choices n, L₀ * power n (-(2*τ)) ≤ L₀ := by
  rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_right (mul_le_mul_left l _) _).trans_eq ?_
  rw [←power_plus np,add_neg_cancel,FirstEquality.power_zero,mul_one]

lemma upper (reg : Dates.Ready cal A w.p Λ d M P) (tiny : cal.theta^2 ≤ (n:ℝ)^τ)
    (iso : Isolated F.base e A.ε) :
    primary e ≤ P.N^τ * (P.N*e.initialScale^3) := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (reg.cert e iso)
  rw [←JumpTest.height m,←m.speed]
  apply (f.deflection m.deflect).trans
  exact mul_le_mul_of_nonneg_right (by rwa [reg.size]) (by unfold effective; positivity [f.hQ,P.hN])

include bd pay iso z peak big in
lemma code (tiny : τ ≤ 1) :
    ∃ i : Choices n,
      z.e.initialScale ∈ Icc (BlockCost.speed (n^2) i) (2*BlockCost.speed (n^2) i) ∧
      primary z.e ∈ Icc (BlockCost.peak (n^2) i) (2*BlockCost.peak (n^2) i) := by
  have reg := (pay.survey.post z.x).1
  have h := upper reg bd.fee.theta iso
  have f := reg.floor z.e
  have a := big
  rw [reg.size] at f a h
  have nn : 1 ≤ (n:ℝ) := by linarith [bd.nn]
  have np := zero_lt_one.trans_le nn
  have l : z.e.initialScale ≤ 1 := min_le_left ..
  have p := reg.setup.pos z.e
  refine BlockCost.shell (by rw [Nat.cast_pow]; positivity) ?_ l ((Real.one_le_rpow nn (by linarith [bd.tp])).trans a) ?_
  swap
  · rw [Nat.cast_pow]
    refine h.trans ?_
    have u : (n:ℝ)^τ ≤ n :=
      (Real.rpow_le_rpow_of_exponent_le nn tiny).trans_eq (Real.rpow_one _)
    rw [sq]
    exact mul_le_mul u (mul_le_of_le_one_right np.le (pow_le_one₀ p.le l)) (by positivity) np.le
  rw [Nat.cast_pow,←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul np.le]
  exact (Real.rpow_le_rpow_of_exponent_le nn (by norm_num : (↑(2:ℕ):ℝ) * -1 ≤ -(1/3))).trans f

end
end CoulombR12.PlainTest
