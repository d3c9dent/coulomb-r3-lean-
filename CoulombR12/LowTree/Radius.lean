import CoulombR12.LowTree.Box

/-! At the ordinary pin and at both separated visits the distance is controlled by the unmarked speed scale. -/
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

open ForceGap (flight)
open Returns (growth)
variable {y₀ : PhasePoint × RoughPin} (fr : Pin F S w cal A Λ d M τ q e y₀)
    (fee : Payment F w cal τ n) (event : Trigger F.base A τ e)
    (ds : d ≤ τ) (dg : 500*gap A ≤ δ) (gn : γ ≤ 100*gap A)
    (ext : Marks.low e σ A.Tbar A.A (δ+2*τ))
    (slow : e.initialScale ≤ P.N^(-γ))

include terms fr fee ds event in
lemma Pin.distance :
    P.r e.left e.right (pin y₀.2.1) ≤ wide P.N (15*gap A) e.initialScale := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have h := (f.hq _ fr.stamp).1
  rw [m.ratio,m.speed] at h
  have l := fr.point
  simp only [Pins.scaleAt,min_eq_left (show max y₀.2.1 0 ≤ P.t₁ from fr.stamp.2)] at l
  have qp := fr.reg.setup.pos e
  have wt : 0 < Dates.mass F.base A e :=
    pos_of_mul_pos_right ((Real.rpow_pos_of_pos P.hN _).trans_le event.least) qp.le
  exact by_point (by linarith [fr.reg.setup.n₃]) qp (f.hsep _ fr.stamp)
    (zero_lt_one.trans_le cal.cq) (by rw [fr.reg.size];exact fee.speed) h wt event.least l
    (by linarith [terms.small,terms.tp])

include terms fr fee ds event off in
lemma Pin.spatial :
    ((n:ℝ)^2)⁻¹ ≤ ‖(pre y₀.2).2.1‖ ∧ ‖(pre y₀.2).2.1‖ ≤ 1 := by
  have nn : 1 ≤ P.N := by linarith [fr.reg.setup.n₃]
  have small := (Initial.wide_control nn A.pp (Marks.eligible off).le (min_le_left ..)).2
  rw [(JumpReading.scale_eq fr.relative).1]
  refine ⟨?_,(fr.distance terms fee event ds).trans ((raise nn (fr.reg.setup.pos _)
    (by unfold PeakTree.gap;linarith [A.pp]) (le_refl _)).trans (small.trans (min_le_left ..)))⟩
  have l := fee.radius
  rw [←fr.reg.size] at l ⊢
  exact le_trans (by rw [sq,mul_inv,←div_eq_mul_inv];exact div_le_div_of_nonneg_right l P.hN.le)
    fr.raw.phase.1

include fr event in
lemma Pin.visits :
    ∃ s ∈ Icc 0 P.t₁, ∃ t ∈ Icc 0 P.t₁, cell σ F.base.L0 ≤ |s-t| ∧
      P.r e.left e.right s ≤ wide P.N (15*gap A) e.initialScale ∧
      P.r e.left e.right t ≤ wide P.N (15*gap A) e.initialScale := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have eq : f.ss = P.N^(-25*gap A) := by
    rw [Profile.ss,m.speed,m.cell]; exact event.second
  obtain ⟨s,i,t,l,far,hit⟩ := f.second_peak (by rw [eq];positivity [P.hN])
  have nn : 1 ≤ P.N := by linarith [fr.reg.setup.n₃]
  rw [m.cell] at far
  rw [m.speed,eq] at hit
  have a := (Real.rpow_le_rpow_of_exponent_le nn
    (show -2*(15*gap A) ≤ -25*gap A by unfold PeakTree.gap;linarith [A.pp])).trans_eq hit.symm
  have h := fr.reg.setup.pos e
  exact ⟨s,i,t,l,far,by_height nn h (f.hsep _ i) (le_min_iff.mp a).1,
    by_height nn h (f.hsep _ l) (le_min_iff.mp a).2⟩

end
end CoulombR12.LowTree
