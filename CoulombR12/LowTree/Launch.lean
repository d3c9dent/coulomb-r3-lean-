import CoulombR12.LowTree.Forecast
import CoulombR12.LowTree.Law

/-! The observed parent and relative velocity induce a launch with the common unforced two-visit signal. -/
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

lemma back (ht : t ∈ Icc 0 σ) (x : PhasePoint)
    (l : ‖x-history P t i‖ ≤ B₁)
    (u : ‖history P t i - F.toDensity.move 0 t (history P 0 i)‖ ≤ ρ)
    (ok : growth F.toDensity * (B₁+ρ) ≤ h) :
    dist (F.toDensity.move t 0 x) (history P 0 i) ≤ h := by
  have g := (F.toDensity.move_lipschitz ht F.origin).dist_le_mul x
    (F.toDensity.move 0 t (history P 0 i))
  rw [F.toDensity.inverse_move F.origin ht] at g
  apply g.trans
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Returns.growth_pos _).le) ok
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add l u)

lemma jump (x y : PhasePoint) :
    ‖x+((0:R3),(y-x).2) - y‖ = ‖x.1-y.1‖ := by
  simp [Prod.norm_def]

include fr terms dg gn fee ds event in
lemma Pin.small :
    P.r e.left e.right (pin y₀.2.1) ≤ wide P.N (width τ δ γ) q := by
  exact (fr.distance terms fee event ds).trans (raise (by linarith [fr.reg.setup.n₃])
    fr.qp (wide_room terms dg gn) fr.speed.1)

include fr terms dg gn fee ds event slow ext in
theorem Pin.launch (mm : 1 ≤ M) :
    JumpPin.Launch F (OrdinaryCost.nearby F S τ n) (wide n (tolerance τ δ γ) q)
      q (JumpTest.cap cal w) M A.Tbar (observation F y₀) := by
  let u := pin y₀.2.1
  have ht : u ∈ Icc 0 σ := ⟨fr.stamp.1,fr.stamp.2.trans fr.reg.stop⟩
  have nn : 1 ≤ P.N := by linarith [fr.reg.setup.n₃]
  have np := P.hN
  have cost := (fee.err (Marks.wide_pos (d:=width τ δ γ) np fr.qp).le).2
  rw [←fr.reg.size,←inflate np,fr.reg.size] at cost
  have h := fr.small terms fee event ds dg gn
  rw [fr.reg.size] at h
  have l := fr.track terms event dg gn ext slow (Or.inl ⟨rfl,rfl⟩) fr.stamp
  have r := fr.track terms event dg gn ext slow (Or.inr ⟨rfl,rfl⟩) fr.stamp
  rw [fr.reg.size] at l r
  have a : KeplerVolume.clock σ y₀.2.1 = u := min_eq_right ht.2
  have b : 0 ≤ wide n (width τ δ γ) q := (Marks.wide_pos (by rw [←fr.reg.size];exact np : 0 < (n:ℝ)) fr.qp).le
  have f : JumpReading.Seen F (OrdinaryCost.nearby F S τ n) (wide n (tolerance τ δ γ) q)
      u (observation F y₀).1 (observation F y₀).2.2 := by
    refine ⟨_,_,fr.forecast terms fee event dg gn ext slow,?_,?_⟩
    · simp only [MarkPins.child,observation,a,fr.root,fr.relative]
      rw [F.toDensity.inverse_move ht F.origin]
      exact back ht _ (by rw [jump];exact h) r cost
    simp only [observation,a,fr.root]
    exact back ht _ (by rw [sub_self,norm_zero];exact b) l cost
  refine ⟨f.parent,fr.domain,fr.early ?_,fr.cap,fun _ => f⟩
  have nn' : 1 ≤ (n:ℝ) := by rw [←fr.reg.size];exact nn
  exact h.trans ((raise nn' fr.qp (show width τ δ γ ≤ tolerance τ δ γ by
    unfold tolerance;linarith [terms.tp]) le_rfl).trans (le_mul_of_one_le_left
      (Marks.wide_pos (zero_lt_one.trans_le nn') fr.qp).le mm))

end
end CoulombR12.LowTree
