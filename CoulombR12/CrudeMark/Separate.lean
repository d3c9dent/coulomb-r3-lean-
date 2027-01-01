import CoulombR12.CrudeMark.Echo

/-! The measured pair satisfies the integrated pin test with a retained height gain. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CrudeMark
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
    (rel : Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x)
      (project a₀.q t₁) (boxScaleP0 n v) y₁)

variable (fit : within F w cal A M τ n) (tp : 0 < τ)

def region (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M τ ξ : ℝ) (n : ℕ) (J₁ : Set PhasePoint) (q y : ℝ) :=
  {x : PhasePoint × RoughPin | q ≤ 1 ∧ (n:ℝ)^(-(1/3:ℝ)) ≤ 2*q ∧
    (n:ℝ)^ξ ≤ 2*y ∧ DatedPin.Separate F J₁ (wide n (price A τ) q)
      q (Measured.size w cal) M A.Tbar x.1 x.2}

lemma enlarge (nn : 1 ≤ N) (qp : 0 < q) (b : ξ ≤ price A τ) :
    wide N ξ q ≤ wide N (price A τ) q :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nn b)
    (Marks.radius_pos (zero_lt_one.trans_le nn) qp).le

include atM out info pay ht sh rel fit bills tp in
theorem separate (h : (n:ℝ)^ξ ≤ 2*L.height j) :
    (y₁.2,(project a₀.q t₁ j,y₁.1 j)) ∈
      region F w cal A M τ ξ n (J₁ ∩ Initial.inner F S n) (L.speed j) (L.height j) := by
  have r := data z info pay ht sh rel
  have tag := PairTree.tag z atM
  have sc := Data.scale info.ready.toFrame r tag
  have f := echo z atM out info pay bills ht sh rel fit
  have np := zero_lt_one.trans_le sc.large
  have g := (Data.impact info.ready.toFrame r tag out).1
  have b : Passages.radius n (L.speed j) ≤ wide n (price A τ) (L.speed j) := by
    simpa only [wide,Real.rpow_zero,mul_one] using enlarge sc.large sc.pos
      (show 0 ≤ price A τ by unfold ForceGap.price;positivity [A.pp])
  refine ⟨sc.top,(Data.bounds r tag).1,h,?_⟩
  exact DatedPin.of_echo (y₀:=(project a₀.q t₁ j,y₁.1 j))
    f np sc.pos (Marks.wide_pos np sc.pos) (Data.time r tag out).1
    ((neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left b (zero_le_one.trans info.ready.M₁)) sc.pos.le)).trans g)
    (Data.velocity info.ready.toFrame r tag out)
    (fun l => (MarkPins.slow sc.large sc.pos l).trans
      (enlarge sc.large sc.pos (by unfold ForceGap.price;linarith [A.pp])))
    (enlarge sc.large sc.pos (by unfold ForceGap.price;linarith [A.pp]))

include atM out info pay ht sh rel in
lemma separate_height :
    (n:ℝ)^(4*Scales.levels w w.g) ≤ 2*L.height j := by
  have r := data z info pay ht sh rel
  have tag := PairTree.tag z atM
  have s := (r.real.separate info.ready.slots obs.hn (obs.hc z.x) j tag out).1
  have u := s.height.le
  rw [(obs.first z.x).setup.size] at u
  exact (Real.rpow_le_rpow_of_exponent_le info.sizes.nn
    (mul_le_mul_of_nonneg_left ((Scales.mono w).antitone a₀.slot) (by norm_num))).trans
    (u.trans ((sh j tag).2 out).2)

end
end CoulombR12.CrudeMark
