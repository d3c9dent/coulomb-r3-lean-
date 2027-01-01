import CoulombR12.BlockHistory.Time

/-! Cost at a prescribed root date. The artificial time is eliminated before pricing the actual Dirac pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockHistory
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
variable {h μ : ℝ} (pair : paired a₀.q j)
    (sz : Scale A τ ξ μ ρ) (fees : JumpScale.Fees F w cal (JumpTest.center cal M) τ n)
    (room : PinDensity.Capacity F (nearby F S n) A.Tbar (JumpTest.cap cal w) M τ n)
    (light : PinDensity.Light w cal A τ n)
    (vp : 0 ≤ v) (margin : 2*ρ+8*τ+10*θ ≤ ξ+δ) (ru : ρ+τ ≤ 1/12)
    (pr : Price F (JumpTest.cap cal w) A.Tbar n τ)
    (band : Band n q h ξ) (ev : Event F.base A τ ξ μ ρ z.e)
    (box : z.e.initialScale ∈ Icc q (2*q))
    (top : primary z.e ∈ Icc h (2*h))

def bins (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (n : ℕ) (s q h τ ρ : ℝ) :=
  FullMark.discard ⁻¹' toMeasurable volume (Witness F S w cal n s q h τ ρ)

lemma measurable : MeasurableSet (bins F S w cal n s q h τ ρ) :=
  (measurableSet_toMeasurable ..).preimage (measurable_fst.prodMk measurable_snd.snd)

include pair info atM sz pr band in
lemma bound (hs : s ∈ Icc 0 σ) (L : Volume.Shell a₀.q) :
    amount (a₀:=a₀) F A j δ L * (volume.prod (laws w cal A v L a₀.F j))
        (bins F S w cal n s q h τ ρ) ≤
      due F (nearby F S n) n q h τ ρ (JumpTest.cap cal w) M A.Tbar θ δ s * Seeds.target θ v a₀ := by
  have np := zero_lt_one.trans_le info.sizes.nn
  have h₁ : volume (FullMark.discard '' bins F S w cal n s q h τ ρ) ≤
      expense (launchSet F (nearby F S n) n q τ ρ (JumpTest.cap cal w) M A.Tbar) n q h τ s := by
    apply (measure_mono (image_preimage_subset _ _)).trans
    rw [measure_toMeasurable]
    exact BlockCost.charge band pr sz.tp sz.peak A.tp sz.pos info.ready.M₁
      (JumpTest.cap_one cal w) hs (fun _ i => i)
  have l := (FullMark.packed w cal A v L a₀.F j pair (bins F S w cal n s q h τ ρ)).trans
    (mul_le_mul_right h₁ _)
  rw [CrudeMark.target θ v atM.1,BlockCost.due,BlockCost.normalize np]
  refine (mul_le_mul_right l (amount (a₀:=a₀) F A j δ L)).trans ?_
  rw [PairTree.amount,mul_mul_mul_comm]
  refine (mul_le_mul_left (PairTree.cancel F A np _) _).trans_eq ?_
  rw [BlockCost.constant,FirstEquality.power,Real.rpow_one,FirstEquality.power]
  ring

end
end CoulombR12.BlockHistory
