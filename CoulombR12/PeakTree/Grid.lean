import CoulombR12.PeakTree.Terms

/-! Choose finite levels for the peak height and product of all other inverse weights, retaining a bound on every neighboring primitive. -/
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

abbrev Index (τ : ℝ) := Fin (⌈2/τ⌉₊+1)
def level (τ : ℝ) (i : Index τ) : ℝ := (i.val:ℝ)*τ

lemma level_nn (p : 0 < τ) (i : Index τ) : 0 ≤ level τ i := by
  unfold level; positivity

lemma grid (tp : 0 < τ) (p : ℝ → Prop) (base : p 0) :
    ∃ i : Index τ, p (level τ i) ∧ (level τ i < 2 → ¬p (level τ i+τ)) := by
  let L := ⌈2/τ⌉₊
  let V := (Finset.range (L+1)).filter fun i : ℕ => p ((i:ℝ)*τ)
  have ne : V.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _),by simpa using base⟩⟩
  let i := V.max' ne
  obtain ⟨a,b⟩ := Finset.mem_filter.mp (V.max'_mem ne)
  refine ⟨⟨i,Finset.mem_range.mp a⟩,b,?_⟩
  change (i:ℝ)*τ < 2 → ¬p (i*τ+τ)
  intro l h
  have r : i < L := by exact_mod_cast ((lt_div_iff₀ tp).mpr l).trans_le (Nat.le_ceil _)
  have y : i+1 ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ r),
    by simpa [add_mul] using h⟩
  exact (Nat.lt_succ_self i).not_ge (Finset.le_max' V _ y)

lemma choose_peak (tp : 0 < τ) (np : 1 < N) (p : 1 ≤ q) (u : q ≤ N^(1+τ))
    (tiny : τ ≤ 1/10000) :
    ∃ i : Index τ, N^(level τ i) ≤ q ∧ q ≤ N^(level τ i + τ) := by
  obtain ⟨i,l,b⟩ := grid tp (fun x => N^x ≤ q) (by simpa)
  refine ⟨i,l,le_of_not_ge (b ?_)⟩
  have y : level τ i ≤ 1+τ := le_of_not_gt fun h =>
    (Real.rpow_lt_rpow_of_exponent_lt np h).not_ge (l.trans u)
  linarith

variable (terms : Terms w A θ η τ)
include terms z main rk in
lemma choose_discount :
    ∃ i : Index τ, large z j (level τ i) ∧
      (level τ i < 2 → Marks.low z.e σ A.Tbar A.A (level τ i + 2*τ)) := by
  obtain ⟨i,l,y⟩ := grid terms.tp (large z j) (by
    simp only [large,neg_zero,power_zero]
    exact PairTree.rest_one terms.ep terms.caps z rk main)
  refine ⟨i,l,?_⟩
  intro p f adj
  by_contra! u
  have tr := obs.first z.x
  rw [←(Marks.wt_cont tr.setup.h0 (show 0 < σ from F.base.hT) A.tp A.ap tr.setup.n₃ f).2] at u
  have h := PairTree.neighbor_rebate terms.ep terms.caps z rk main
    (show η < level τ i+2*τ by linarith [terms.tp,terms.step,level_nn terms.tp i]) ⟨f,adj,u.le⟩
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [obs.hn])
  exact y p (h.trans (power_le nn (by linarith [terms.tp])))

end
end CoulombR12.PeakTree
