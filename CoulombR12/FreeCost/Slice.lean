import CoulombR12.FreeCost.Dyad

/-! Integrate each measured annulus by its full mass or by the two visits after the phase change. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeCost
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

structure Record (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (M τ ρ q : ℝ) (n : ℕ) (y : PhasePoint × RoughPin) : Prop where
  spatial : ((n:ℝ)^2)⁻¹ ≤ ‖(pre y.2).2.1‖ ∧ ‖(pre y.2).2.1‖ ≤ 1
  speed : q/cal.Cq ≤ TreeVolume.scale n (pre y.2).2
  top : q ≤ 1
  box : ∀ p : ℝ, 0 ≤ p → ‖(pre y.2).2.1‖ ≤ p →
    OrdinaryCost.Box (spanR F.base w.β) (PlainJump.size cal w M * p)
      (PlainJump.size cal w M * q) (-A.Tbar) σ y
  code : q ≤ wide n (ρ+2*τ) q ∨
    JumpPin.Launch F (OrdinaryCost.nearby F S τ n) (wide n ρ q)
      q (JumpTest.cap cal w) M A.Tbar (observation F y)

variable (bd : Bounds F S w cal A M τ n)
include bd op ord out qp in
theorem slice (rp : 0 ≤ ρ) (pp : 0 < p)
    (h : ∀ y ∈ Y, Record F S w cal A M τ ρ q n y) :
    (volume.prod (laws w cal A v L a₀.F j)) (ringSet Y p) ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+9*τ)/q) := by
  rcases Y.eq_empty_or_nonempty with s|⟨y,u⟩
  · simp [ringSet,s]
  have nn : 1 ≤ (n:ℝ) := by linarith [bd.nn]
  have np := zero_lt_one.trans_le nn
  have qu := (h _ u).top
  have mins : ∀ x ∈ ringSet Y p, p/2 ≤ ‖(pre x.2).2.1‖ ∧
      q/cal.Cq ≤ TreeVolume.scale n (pre x.2).2 :=
    fun x i => ⟨i.2.1,(h _ i.1).speed⟩
  by_cases b₀ : q ≤ wide n (ρ+2*τ) q
  · have z : 1*q^2 ≤ wide n (ρ+2*τ) q ^ 2 := by
      rw [one_mul];exact pow_le_pow_left₀ qp.le b₀ _
    rw [show -1+2*ρ+9*τ = -1+2*(ρ+2*τ)+5*τ by ring]
    exact OrdinaryCost.box_price (s:=-A.Tbar) (t:=σ) bd.nn bd.fl op ord out bd.light qp
      (zero_le_one.trans (TreeVolume.boundsR F.base w.β).1) pp (PlainJump.size_pos ..).le
      (add_nonneg (show 0 ≤ σ from F.base.hT.le) A.tp.le) zero_le_one (by simp) bd.tp.le
      bd.cost z mins (fun x i => (h _ i.1).box _ pp.le i.2.2)
  have d := OrdinaryCost.joint (v:=v) (L:=L) bd.nn bd.fl op ord out bd.light qp pp mins
  have t := PlainPrice.ratio np qu bd.tp (lt_of_not_ge b₀) nn qp
  have pl : (n:ℝ)^(-(1:ℝ)) ≤ wide n ρ q := le_trans
    (Real.rpow_le_rpow_of_exponent_le nn (by linarith)) (Marks.split np qp qu)
  have law := LowTree.law (Y:=ringSet Y p) bd.room nn bd.tp.le qp pp pl
    (t.2.trans (Real.rpow_le_rpow_of_exponent_le nn (by linarith [bd.tp])))
    (fun x i => ⟨i.2.2,(h _ i.1).code.resolve_left b₀⟩)
  exact ((d.trans (mul_le_mul_right law _)).trans
    (PinDensity.density_price np qp pp bd.light)).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le nn
        (by linarith [bd.tp])) qp.le))

end
end CoulombR12.FreeCost
