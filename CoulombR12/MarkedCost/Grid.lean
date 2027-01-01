import CoulombR12.BlockHistory.Block

/-! A finite mesh converts the remaining inverse product into an upper bound for the external weights. -/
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

abbrev Width (A : Graph.Settings) (η : ℝ) := Fin (⌈100*A.ψ/(2*η)⌉₊+1)

def rebate (η : ℝ) (i : ℕ) := i*(2*η)
def external (A : Graph.Settings) (η : ℝ) (i : ℕ) := min (100*A.ψ) (rebate η i+2*η)

lemma successor (η : ℝ) (i : ℕ) : rebate η (i+1) = rebate η i + 2*η := by
  unfold rebate;push_cast;ring

include ep in
lemma step (i : ℕ) : 0 ≤ rebate η i ∧ 0 ≤ external A η i ∧
    external A η i ≤ 100*A.ψ ∧ external A η i ≤ rebate η i + 2*η := by
  have p : 0 ≤ rebate η i := by unfold rebate;positivity
  exact ⟨p,le_min (by positivity [A.pp]) (by linarith),min_le_left ..,min_le_right ..⟩

include ep caps z atM pay in
lemma select :
    ∃ i : Width A η, large z j (rebate η i.val) ∧
      Marks.low z.e σ A.Tbar A.A (external A η i.val) := by
  have u := (pay.survey.post z.x).1
  have g := (u.test.marked_bound atM.2.1).2
  let L := ⌈100*A.ψ/(2*η)⌉₊
  have e : 100*A.ψ ≤ rebate η L := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have p : large z j (rebate η 0) := by
    simp only [large,rebate,Nat.cast_zero,zero_mul,neg_zero,power_zero]
    exact PairTree.rest_one ep caps z atM.1 (PairTree.named z atM)
  let V := (Finset.range (L+1)).filter fun i => large z j (rebate η i)
  have ne : V.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),p⟩⟩
  let i := V.max' ne
  obtain ⟨a,b⟩ := Finset.mem_filter.mp (V.max'_mem ne)
  refine ⟨⟨i,Finset.mem_range.mp a⟩,b,?_⟩
  change Marks.low z.e σ A.Tbar A.A (external A η i)
  rw [external,←successor]
  rcases le_total (100*A.ψ) (rebate η (i+1)) with y|y
  · rw [min_eq_left y];exact g
  rw [min_eq_right y]
  have s : 0 ≤ rebate η i := by unfold rebate;positivity
  refine CrudeMark.low ep caps z atM (by rw [successor];linarith) ?_
  intro h
  have l : i+1 ≤ L := by
    unfold rebate at e y
    exact_mod_cast le_of_mul_le_mul_right (y.trans e) (by positivity)
  have r : i+1 ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),h⟩
  exact (Nat.lt_succ_self i).not_ge (Finset.le_max' V _ r)

end
end CoulombR12.MarkedCost
