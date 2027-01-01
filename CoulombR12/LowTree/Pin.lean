import CoulombR12.LowTree.Scale

/-! The low test uses the ordinary point constraint, including times in the initial shear interval. -/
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

structure Pin (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M τ q : ℝ) (e : LocalEdge P) (y : PhasePoint × RoughPin) : Prop where
  reg : Dates.Ready cal A w.p Λ d M P
  act : Restore.Actual F.base P
  control : ForceGap.Control F.base w A τ P
  start : ∀ i, history P 0 i ∈ Initial.inner F S n
  iso : Isolated F.base e A.ε
  qp : 0 < q
  speed : e.initialScale ∈ Icc q (2*q)
  time : y.2.1 ∈ Dates.domain A e
  point : Pins.scaleAt e y.2.1 ≤ P.N^(-1/2+d) * (Dates.mass F.base A e)^(-1/2:ℝ)
  raw : TreeVolume.Ranges P F.base A.A w.β e.left e.right (pin y.2.1)
  root : y.1 = history P (pin y.2.1) e.left
  relative : (pre y.2).2 = history P (pin y.2.1) e.right-history P (pin y.2.1) e.left

variable {y₀ : PhasePoint × RoughPin} (fr : Pin F S w cal A Λ d M τ q e y₀)
include fr

lemma Pin.stamp : pin y₀.2.1 ∈ Icc 0 P.t₁ :=
  ⟨le_max_right ..,max_le fr.time.2 fr.reg.date.le⟩

lemma Pin.domain : y₀.2.1 ∈ Icc (-A.Tbar) σ :=
  ⟨(neg_le_neg (min_le_left ..)).trans fr.time.1,fr.time.2.trans fr.reg.stop⟩

lemma Pin.early {p : ℝ} (rad : P.r e.left e.right (pin y₀.2.1) ≤ p) :
    -(p/q) ≤ y₀.2.1 := by
  rcases le_total y₀.2.1 0 with t|t
  · rw [pin,max_eq_right t] at rad
    exact le_trans (neg_le_neg (le_trans (min_le_right ..)
      ((div_le_div_of_nonneg_left (norm_nonneg _) fr.qp fr.speed.1).trans
        (div_le_div_of_nonneg_right rad fr.qp.le)))) fr.time.1
  exact le_trans (neg_nonpos.mpr (div_nonneg
    ((norm_nonneg _).trans rad) fr.qp.le)) t

lemma Pin.scale :
    q/cal.Cq ≤ TreeVolume.scale n (pre y₀.2).2 := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have u := JumpReading.scale_eq fr.relative
  rw [←fr.reg.size,u.2]
  have c := (f.hq _ fr.stamp).1
  rw [m.ratio,m.speed] at c
  exact (div_le_div_of_nonneg_right fr.speed.1 (zero_le_one.trans cal.cq)).trans c

end
end CoulombR12.LowTree
