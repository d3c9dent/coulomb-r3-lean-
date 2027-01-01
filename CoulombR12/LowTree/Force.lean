import CoulombR12.LowTree.Scale

/-! Keep the speed saving in the external primitive separate from the direct impulse of the tested edge. -/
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

open Passages.Individual (signal g)
open Marks (raw)
open ForceGap (Control single_pay flight)


def width (τ δ γ : ℝ) := (δ-γ)/2 + 2*τ

variable (setup : Graph.Setup P) (p : Restore.Actual B P) (fees : Control B w A τ P)
    (ext : Marks.low e B.T A.Tbar A.A (δ+2*τ))
    (paid : Trigger B A τ e)
    (slow : e.initialScale ≤ P.N^(-γ))
    (dg : 500*gap A ≤ δ) (gn : γ ≤ 100*gap A)

include setup p fees terms ext paid slow dg gn in
lemma force (side : (i = e.left ∧ l = e.right) ∨ (i = e.right ∧ l = e.left))
    (ht : t ∈ Icc 0 P.t₁) :
    ‖Restore.unpaid B P i t‖ ≤ ForceGap.rate B w * wide P.N (width τ δ γ) e.initialScale := by
  have ne : i ≠ l := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e.property.2.2
    exact e.property.2.2.symm
  have g₁ : ‖g B P i l t‖ ≤ signal B e P.t₁ := by
    obtain ⟨_,_,_,_,_,sys⟩ := p.sys
    have m := (Individual.signal_le sys e p.ph.nn le_rfl).mp (le_refl _) t ht t ht
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans m
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans m
  have a := Restore.from_zero p (by simpa using ne : i ∉ ({l} : Finset (Fin n))) ht
  rw [Finset.sum_singleton] at a
  have nn : 1 ≤ P.N := by linarith [setup.n₃]
  have q₁ := setup.pos e
  have tp := terms.tp
  have a₁ := terms.small
  have dp : 0 ≤ δ+2*τ := by linarith
  have x := rebate nn q₁ slow (show 2*((δ+2*τ)/2+τ)-γ ≤ 2*width τ δ γ by unfold width;linarith)
  have y := raise nn q₁ (show 102*τ/2+τ ≤ width τ δ γ by unfold width;linarith) (le_refl _)
  refine (norm_le_norm_sub_add _ (∫ u in (0:ℝ)..t, Restoration.single P i l u)).trans ?_
  rw [a,ForceGap.rate,add_mul]
  exact add_le_add (g₁.trans ((fees.external e _ dp ext).trans
    (mul_le_mul_of_nonneg_left x (Marks.const_pos B w.β).le)))
    ((single_pay p.ph e side ⟨le_rfl,p.ph.nn⟩ ht).trans
      ((fees.direct e _ _ q₁ paid.upper).trans (mul_le_mul_of_nonneg_left y (bulkTraceConst_pos B w.β).le)))

include setup terms dg gn in
lemma compare (p : Restore.Actual F.base P) (fees : Control F.base w A τ P)
    (ext : Marks.low e σ A.Tbar A.A (δ+2*τ)) (paid : Trigger F.base A τ e)
    (slow : e.initialScale ≤ P.N^(-γ))
(side : (i = e.left ∧ l = e.right) ∨ (i = e.right ∧ l = e.left))
    (ht : t ∈ Icc 0 P.t₁) :
    ‖history P t i - F.toDensity.move 0 t (history P 0 i)‖ ≤
      flight F.base w * wide P.N (width τ δ γ) e.initialScale := by
  have h := Successive.flight p (fun _ a => force terms setup p fees ext paid slow dg gn side a)
    (history P 0 i) ht
  rw [← Initial.reference F (show t ∈ Icc 0 σ from ⟨ht.1,ht.2.trans p.stop⟩)]
  rw [sub_self,norm_zero,zero_add,mul_right_comm] at h
  exact h


end
end CoulombR12.LowTree
