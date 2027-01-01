import CoulombR12.BlockCost.Sum

/-! A blocked marked edge has a code in the finite grid even if its recorded height is discarded. -/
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

open BlockCost (Code speed)

include info pay atM ev pair sz in
lemma exists_code (nu : 4*w.p.nu ≤ 1) :
    ∃ i : Code n, Band n (speed n i) (BlockCost.peak n i) ξ ∧
      z.e.initialScale ∈ Icc (speed n i) (2*speed n i) ∧
      primary z.e ∈ Icc (BlockCost.peak n i) (2*BlockCost.peak n i) := by
  have h := (pay.survey.post z.x).1
  have nn := info.sizes.nn
  have np := zero_lt_one.trans_le nn
  have l := ((CrudeMark.paired_eq z atM).mp pair).2
  have b := ev.big
  have q := h.floor z.e
  rw [Extraction.level,h.size] at l
  rw [h.size] at b q
  have u : primary z.e ≤ (n:ℝ) := by
    refine l.trans ?_
    conv_rhs => rw [←Real.rpow_one (n:ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le nn
    have p : Scales.levels w (a₀.i+1) ≤ w.p.nu := by
      rw [←Scales.start];exact (Scales.mono w).antitone (Nat.zero_le _)
    linarith
  have m : (n:ℝ)⁻¹ ≤ z.e.initialScale := by
    rw [←Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le nn (by norm_num : (-1:ℝ) ≤ -(1/3))).trans q
  have e := (Real.one_le_rpow nn (by linarith [sz.tp,sz.peak] : 0 ≤ ξ)).trans b
  obtain ⟨i,a,r⟩ := BlockCost.shell np m (min_le_left ..) e u
  refine ⟨i,⟨?_,a.1.trans (min_le_left ..),q.trans a.2,?_,b.trans r.2⟩,a,r⟩
  · unfold speed Initial.dyad;positivity
  unfold BlockCost.peak Initial.dyad;positivity

end
end CoulombR12.BlockHistory
