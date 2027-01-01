import CoulombR12.ExtraReading.Values

/-! Reflection of a negative measuring date with no loss of the small spatial radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExtraReading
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
open LowTree (Pin Trigger Payment width tolerance observation)
open TreeVolume (spanR)
variable {p : ℝ} (fee : Payment F w cal τ n) (ds : d ≤ τ)
    (op : ¬tagged a₀.F a₀.q j) (ord : j.val ∈ a₀.q.order.forest.edgeSet)
    (qp : 0 < q) (mm : 1 ≤ M) {Y : Set (PhasePoint × RoughPin)}
    (dg : 500*gap A ≤ δ) (gn : γ ≤ 100*gap A)
    {L₀ : ℝ≥0∞}

open Returns (Force growth growth_pos)
open Returns.Chart (gap_move all_times)
open SignedFlight (Side)
open CoreForce (Follows)
open DatedForce (data arrange phases Visit)
open KeplerVolume (Sample)
open OrdinaryCost (nearby)
variable {y₀ : Sample} {U : Force σ} {J₂ : Set PhasePoint}
    (fr : Pin F S w cal A Λ d M τ q e y₀)
    (side : Side e i l) (event : Trigger F.base A τ e)
    (forced : Follows F P i U D)
    (smooth : Follows F P l 0 D)
    (speed : q ≤ 1) (flex : U.cost ≤ q)
    (spatial : P.r e.left e.right (pin y₀.2.1) ≤ q)
    (room : D ≤ (n:ℝ)^(-τ))
attribute [local irreducible] Force.go

def factor (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base) :=
  1+2*growth F.toDensity * JumpTest.cap cal w

lemma factor_pos (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base) :
    0 < factor F w cal := by
  unfold factor
  positivity [growth_pos F.toDensity,zero_lt_one.trans_le (JumpTest.cap_one cal w)]

include fr in
lemma times :
    pin y₀.2.1 ∈ Icc 0 σ ∧
      |(|y₀.2.1|) - pin y₀.2.1| ≤ radius y₀/q := by
  have a := fr.early (dist_eq fr).ge
  have b : 0 ≤ radius y₀/q := div_nonneg (norm_nonneg _) fr.qp.le
  refine ⟨⟨fr.stamp.1,fr.stamp.2.trans fr.reg.stop⟩,?_⟩
  rcases le_total 0 y₀.2.1 with h|h
  · rw [abs_of_nonneg h,pin,max_eq_left h,sub_self,abs_zero]
    exact b
  rw [abs_of_nonpos h,pin,max_eq_right h,sub_zero,abs_neg,abs_of_nonpos h]
  exact neg_le.mp a

include fr in
lemma folded (bar : radius y₀/q ≤ σ) : |y₀.2.1| ∈ Icc 0 σ := by
  refine ⟨abs_nonneg _,abs_le.mpr ⟨?_,fr.time.2.trans fr.reg.stop⟩⟩
  exact (neg_le_neg bar).trans (fr.early (dist_eq fr).ge)

include fr in
lemma middle (U : Force σ) (i l : Fin n) :
    U.go F.toDensity 0 (pin y₀.2.1) (stamp F P i l U y₀.2.1).1 = history P (pin y₀.2.1) i ∧
    F.toDensity.move 0 (pin y₀.2.1) (stamp F P i l U y₀.2.1).2 = history P (pin y₀.2.1) l := by
  have a := (times fr).1
  simp only [stamp,U.go_comp F.toDensity a F.origin a,U.go_self F.toDensity a,
    F.toDensity.move_comp a F.origin a,F.toDensity.move_self a,and_self]

include fr side flex spatial in
lemma first (bar : radius y₀/q ≤ σ) :
    Returns.Chart.gap F.toDensity U 0 (stamp F P i l U y₀.2.1) |y₀.2.1| ≤
      factor F w cal * radius y₀ := by
  have a := (times fr).1
  have cp := JumpTest.cap_one cal w
  have h := flex.trans (le_mul_of_one_le_left fr.qp.le cp)
  let x := stamp F P i l U y₀.2.1
  have y := middle fr U i l
  have g : dist (U.go F.toDensity 0 (pin y₀.2.1) x.1)
      (F.toDensity.move 0 (pin y₀.2.1) x.2) ≤ JumpTest.cap cal w*q := by
    rw [show x = _ from (rfl : x = stamp F P i l U y₀.2.1),y.1,y.2]
    exact separation fr side spatial
  have r : Returns.Chart.gap F.toDensity U 0 x (pin y₀.2.1) = radius y₀ := by
    unfold Returns.Chart.gap x
    rw [Force.zero_go,y.1,y.2,radial side,dist_eq fr]
  have b := gap_move F.toDensity U 0 x a (folded fr bar)
    (Q:=2*growth F.toDensity*(JumpTest.cap cal w*q))
    (fun u hu => by
      rw [Force.zero_go]
      exact (le_max_right ..).trans (all_times h a g hu))
  rw [r] at b
  refine b.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (times fr).2
    (by positivity [growth_pos F.toDensity,fr.qp,zero_lt_one.trans_le cp])) _).trans_eq ?_)
  unfold factor
  have p := fr.qp
  field_simp

end
end CoulombR12.ExtraReading
