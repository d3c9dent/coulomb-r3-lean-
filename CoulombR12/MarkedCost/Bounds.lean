import CoulombR12.MarkedCost.Powers

/-! All analytic costs used on marked trees hold eventually at the original return threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkedCost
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

open JumpTest (Scale Event)
open PinDensity (nearby scaleP)
open BlockVolume (Index date date_mem)
open BlockCost (Band Price step expense due launchSet)
variable {h μ : ℝ}
variable {ν : ℝ}
open CrudeMark (large Return Short)
open FirstEquality (power_zero)

structure Bounds (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (M τ : ℝ) (n : ℕ) : Prop where
  bills : ForceGap.Uniform F w A τ n
  fees : JumpScale.Fees F w cal (JumpTest.center cal M) τ n
  room : PinDensity.Capacity F (nearby F S n) A.Tbar (JumpTest.cap cal w) M τ n
  light : PinDensity.Light w cal A τ n
  price : Price F (JumpTest.cap cal w) A.Tbar n τ
  count : (Fintype.card (BlockCost.Code n):ℝ≥0∞) ≤ power n τ
  major : CrudeMark.Major cal A τ n
  cap : ∀ J₁ : Set PhasePoint, J₁ ⊆ Initial.inner F S n → CrudeMark.Capacity F w cal A M τ n J₁
  crude : CrudeMark.Light F w cal A τ n
  within : CrudeMark.within F w cal A M τ n
  bk : volume (PairTree.starting F A S n) ≤ power n (-2+61*A.ψ)

theorem bounds (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (cal : Calibration F.base) (t : Terms w A Λ θ v η τ)
    (hw : returnCondition W F.toDensity) (fine : Initial.fineMark A.ψ)
    (mp : 0 ≤ M) (time : A.Tbar ≤ 1) (gamma : w.γ < τ) :
    ∀ᶠ n : ℕ in atTop, Bounds F S w cal A M τ n := by
  have h := t.tp
  filter_upwards [ForceGap.uniform F w A time gamma,
    tendsto_natCast_atTop_atTop.eventually (JumpScale.fees F w cal (JumpTest.center cal M) h),
    PinDensity.capacity F S hw A.tp.le (JumpTest.cap_one cal w) mp h,
    tendsto_natCast_atTop_atTop.eventually (PinDensity.light w cal A h),
    tendsto_natCast_atTop_atTop.eventually (BlockCost.price F (JumpTest.cap cal w) A.Tbar h),
    BlockCost.count h,tendsto_natCast_atTop_atTop.eventually (CrudeMark.major cal A h),
    CrudeMark.capacity h t.small w cal S hw mp,
    tendsto_natCast_atTop_atTop.eventually (CrudeMark.light F w cal A h),
    tendsto_natCast_atTop_atTop.eventually (ForceGap.fits F w cal A mp h),
    PairTree.tickets (A:=A) F fine hw S] with n a b c d e f g i j k l
  exact ⟨a,b,c,d,e,f,g,i,j,k,l⟩

end
end CoulombR12.MarkedCost
