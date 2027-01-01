import CoulombR12.CrudeMark.Discount

/-! The local two-pin integral on a tree, with the exact absence of omitted internal edges. -/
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

variable (cap : Capacity F w cal A M τ n (J₁ ∩ Initial.inner F S n))
    (lg : Light F w cal A τ n)
    (vp : 0 ≤ v) {E : Set (PhasePoint × RoughPin)}

include info out cap lg vp in
lemma bound (tag : tagged a₀.F a₀.q j) (L : Volume.Shell a₀.q)
    (sub : E ⊆ region F w cal A M τ ξ n (J₁ ∩ Initial.inner F S n) (L.speed j) (L.height j)) :
    PairTree.amount (a₀:=a₀) F A j δ L *
      (volume.prod (laws w cal A v L a₀.F j)) E ≤ power n (-δ+cost A τ ξ) := by
  rcases E.eq_empty_or_nonempty with e|⟨x,i⟩
  · rw [e,measure_empty,mul_zero];exact bot_le
  have nn : 3 ≤ (n:ℝ) := by exact_mod_cast obs.hn
  have np := zero_lt_one.trans_le info.sizes.nn
  have ctrl := info.ready.fees.control a₀.q vp info.ready.hi j
  let _ : IsFiniteMeasure (Volume.ordinaryLaw w F.base A v a₀.q j) :=
    ⟨ctrl.mass.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨q,l,h,_⟩ := sub i
  have b := cap _ (L.pos j) q l ctrl (Volume.extent_pos w F.base) E
    (fun _ i => (sub i).2.2.2)
  rw [PairTree.amount,mul_comm _ (power n _),mul_assoc,power_plus np,
    Volume.price_eq _ _ _ _ _ _ _ out,ite_eq_left tag,Measure.prod_smul_right,
    smul_apply,smul_eq_mul]
  exact mul_le_mul_right ((mul_le_mul_right (mul_le_mul_right b _) _).trans
    (discount nn lg (L.pos j) (L.hp j) h)) _

def bins (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M τ ξ v : ℝ) (n : ℕ) (J : Set PhasePoint)
    {H : Full n} (a₀ : Specification.Route w H) (j : Ed a₀.q) (L : Volume.Shell a₀.q) :=
  toMeasurable (volume.prod (laws w cal A v L a₀.F j))
    (region F w cal A M τ ξ n J (L.speed j) (L.height j))

lemma target (θ v : ℝ) (rk : graphNullity (graphOf a₀).coe = 0) :
    Seeds.target θ v a₀ = power n (-1-10*θ) := by
  have h : graphNullity a₀.J.coe = 0 := (Spread.rank_map _ a₀.conn).trans rk
  simp [Seeds.target,a₀.rank_one (h.le.trans (Nat.zero_le _))]

end
end CoulombR12.CrudeMark
