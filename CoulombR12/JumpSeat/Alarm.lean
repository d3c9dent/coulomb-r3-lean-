import CoulombR12.JumpSeat.Offer

/-! At the first marked weight alarm the flight is fast and its second peak is small. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpSeat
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
open TreeVolume (Config)
open Specification (Seat)
open Admission (Eligible domain)
open PairTree (charge measurable_charge)
open Restriction (localCost)
variable {K : ℝ≥0∞} {μ : ℝ} {mask : X → Prop} {dateFn : ℝ → ℝ} (fm : Measurable dateFn)
    {bins : Volume.Shell a₀.q → Set (PhasePoint × RoughPin)}
    (me : ∀ L, MeasurableSet (bins L)) (mj : j ∈ internal a₀)
    {u : MeasurableSet (domain obs d M ε η k (b+1) a₀ mask)}
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)

open PinDensity (Reading nearby)
open JumpTest (Scale Event cap)
variable (sz : Scale A τ ξ μ ρ) (fees : JumpScale.Fees F w cal (JumpTest.center cal M) τ n)
    (room : PinDensity.Capacity F (nearby F S n) A.Tbar (cap cal w) M τ n)
    (light : PinDensity.Light w cal A τ n)
    (vp : 0 ≤ v)
variable (major : CrudeMark.Major cal A τ n)
    (tp : 0 < τ) (tiny : ForceGap.price A τ ≤ 1/12)
    (save : 7*τ+10*θ ≤ A.ψ) (pos : 0 ≤ θ)

include info pay atM major tp pos save in
theorem short (h : CrudeMark.Short z j) :
    Event F.base A τ (100*A.ψ-τ) A.ψ (A.ψ+τ) z.e := by
  have u := (pay.survey.post z.x).1
  have a := u.cert z.e (u.marks _ atM.2.1)
  have b := CrudeMark.spike z atM pay major h.1
  have g : w.p.nu ∈ Λ := by rw [←Scales.start];exact info.ready.slots.all 0 (Nat.zero_le _)
  have n₀ := u.jump.one
  have n₁ : 1 < (obs.paths z.x).N := by linarith [u.setup.n₃]
  have l := info.ready.tiny
  have p := w.p.hnu_pos
  have d : (obs.paths z.x).N^(2*w.p.nu) < primary z.e :=
    (Real.rpow_lt_rpow_of_exponent_lt n₁ (by linarith [A.pp])).trans_le b
  have cap₀ := u.test.marked_cap atM.2.1 a u.jump g d
  have q : cal.theta^2 ≤ (obs.paths z.x).N^(10*A.ψ) :=
    (u.scale _ g).trans (Real.rpow_le_rpow_of_exponent_le n₀ (by linarith [A.pp]))
  refine ⟨atM.2.1,b,h.2.2,Or.inl ⟨?_,cap₀.trans
    (Real.rpow_le_one_of_one_le_of_nonpos n₀ (by linarith)),by linarith⟩⟩
  apply lt_of_not_ge
  intro slow
  have r := Extraction.slow_height a (obs.paths z.x).hN q slow
  exact (Real.rpow_lt_rpow_of_exponent_lt n₁
    (by linarith [A.pp] : 4*(10*A.ψ) < 100*A.ψ-τ)).not_ge (b.trans r)

end
end CoulombR12.JumpSeat
