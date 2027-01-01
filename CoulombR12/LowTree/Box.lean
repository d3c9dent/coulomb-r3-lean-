import CoulombR12.LowTree.Pin
import CoulombR12.LowTree.Payment

/-! Velocity and position ranges at an ordinary, possibly negative, date. -/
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

include fr
lemma Pin.velocity :
    ‖(pre y₀.2).2.2‖ ≤ 2*(CoreEstimate.range F.base w.β * cal.Cq)*q := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have b : f.Q ∈ Icc q (2*q) := by rw [m.speed];exact fr.speed
  have a := (f.hq _ fr.stamp).2
  rw [m.ratio] at a
  let R := CoreEstimate.range F.base w.β
  have rp : 1 ≤ R := CoreEstimate.range_one _ _
  have zp : 0 ≤ R := zero_le_one.trans rp
  have raw : CoreEstimate.raw P e (pin y₀.2.1) ≤ R := CoreEstimate.raw_bound fr.raw
  have coeff : CoreEstimate.raw P e (pin y₀.2.1) ≤
      R * P.qScale e.left e.right (pin y₀.2.1) := by
    change _ ≤ R * min 1 (CoreEstimate.raw P e (pin y₀.2.1))
    rw [mul_min_of_nonneg _ _ zp,mul_one]
    exact le_min raw (le_mul_of_one_le_left
      (by unfold CoreEstimate.raw GroupSystem.r; positivity) rp)
  have u : ‖(pre y₀.2).2.2‖ = ‖P.vRel e.left e.right (pin y₀.2.1)‖ := by
    rw [fr.relative,Prod.snd_sub]
    exact norm_sub_rev _ _
  rw [u]
  
  refine le_trans ?_ (coeff.trans ((mul_le_mul_of_nonneg_left
    (a.trans (mul_le_mul_of_nonneg_left b.2 (zero_le_one.trans cal.cq))) zp).trans_eq
      (by unfold R; ring)))
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))

lemma Pin.cap : ‖(pre y₀.2).2.2‖ ≤ JumpTest.cap cal w * q := by
  refine fr.velocity.trans (mul_le_mul_of_nonneg_right ?_ fr.qp.le)
  rw [JumpTest.cap,CoreEstimate.speedCost]
  nlinarith [sq_nonneg (CoreEstimate.range F.base w.β * cal.Cq - 1)]

lemma Pin.box {p : ℝ} (pp : 0 ≤ p) (r : ‖(pre y₀.2).2.1‖ ≤ p) :
    OrdinaryCost.Box (TreeVolume.spanR F.base w.β) (PlainJump.size cal w M * p)
      (PlainJump.size cal w M * q) (-A.Tbar) σ y₀ := by
  have l : 1 ≤ PlainJump.size cal w M := le_trans
    (by linarith [one_le_mul_of_one_le_of_one_le (CoreEstimate.range_one F.base w.β) cal.cq] :
      1 ≤ 2*(CoreEstimate.range F.base w.β*cal.Cq)) (le_max_right ..)
  exact ⟨by rw [fr.root];exact fr.raw.root,fr.domain,r.trans (le_mul_of_one_le_left pp l),
    fr.velocity.trans (mul_le_mul_of_nonneg_right (le_max_right ..) fr.qp.le)⟩

end
end CoulombR12.LowTree
