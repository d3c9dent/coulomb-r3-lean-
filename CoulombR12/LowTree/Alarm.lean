import CoulombR12.PeakTree.Total

/-! At low primary height only the first unmarked alarm can sound, and its second height attains the stopping bound. -/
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

structure Trigger (B : VlasovBackground) (A : Graph.Settings) (τ : ℝ) (e : LocalEdge P) : Prop where
  high : P.N^(-25*gap A) ≤ primary e
  second : secondary e (cell B.T B.L0) = P.N^(-25*gap A)
  upper : e.initialScale * Marks.weight e B.T A.Tbar A.A ≤ P.N^(102*τ)
  least : P.N^(-25*gap A-τ) ≤ e.initialScale * Marks.weight e B.T A.Tbar A.A
  other : Marks.neighbor e B.T A.Tbar A.A (P.N^(500*gap A)) P.t₁

include terms core reg off iso alarm low in
theorem trigger : Trigger F.base A τ e := by
  have nn : 1 < P.N := by linarith [reg.setup.n₃]
  have np := P.hN
  have hp := terms.tp
  have v := terms.small
  have cut : -A.ψ/40 = -25*gap A := by unfold PeakTree.gap; ring
  have th : A.ψ/2 = 500*gap A := by unfold PeakTree.gap;ring
  have cap : secondary e (cell σ F.base.L0) ≤ P.N^(-25*gap A) :=
    (reg.facts _ off iso).cap.trans_eq (by rw [cut])
  obtain ⟨f,m⟩ := CoreEstimate.match_of (reg.cert e iso)
  have eq : f.ss = secondary e (cell σ F.base.L0) := by
    rw [Profile.ss,m.speed,m.cell];rfl
  have g : primary e * secondary e (cell σ F.base.L0) < P.N^(-4*gap A) := by
    refine lt_of_le_of_lt (mul_le_mul low cap (eq ▸ f.hss) (by positivity)) ?_
    rw [←Real.rpow_add np]
    apply Real.rpow_lt_rpow_of_exponent_lt nn
    linarith
  have u : e.initialScale * Marks.weight e σ A.Tbar A.A ≤ P.N^(102*τ) := by
    refine (CrudeMark.upper_mass reg core.major iso).trans
      ((mul_le_mul_of_nonneg_left low (Real.rpow_pos_of_pos np _).le).trans_eq ?_)
    rw [←Real.rpow_add np];ring_nf
  rcases alarm with ⟨x,y⟩|y|⟨_,y⟩
  · rw [th] at x
    rw [cut] at y
    have h : P.N^(-25*gap A) ≤ primary e :=
      le_trans (show _ ≤ secondary e (cell σ F.base.L0) from y) (by rw [←eq,←JumpTest.height m];exact f.secondary)
    refine ⟨h,le_antisymm cap y,u,?_,?_⟩
    · apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np τ)
      rw [←Real.rpow_add np,add_sub_cancel,←mul_assoc]
      exact h.trans (PairStage.conversion reg core.plain.conv iso)
    rcases x with b|b
    · rw [(Marks.wt_cont reg.setup.h0 (show 0 < σ from F.base.hT) A.tp A.ap reg.setup.n₃ e).2] at b
      exact False.elim ((Real.rpow_lt_rpow_of_exponent_lt nn
        (show 102*τ < 500*gap A by linarith)).not_ge (b.trans u))
    exact b
  · exact False.elim (g.not_ge (le_trans
      (Real.rpow_le_rpow_of_exponent_le nn.le (show -4*gap A ≤ gap A by linarith)) y))
  exact False.elim (g.not_ge y)

end
end CoulombR12.LowTree
