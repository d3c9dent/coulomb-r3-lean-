import CoulombR12.ExtraCost.Power

/-! Shellwise estimate and radial summation at a fixed force and orientation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExtraCost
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
open ExtraReading (factor radius)
open Marks (raw)
open FixedForce (pos mono)
open Returns.Chart (multiplier multiplier_pos)
variable {x R γ₀ : ℝ} (nn : 1 ≤ N) (tp : 0 < τ) (slow : 4 ≤ N^τ)
    (uc : U.cost ≤ raw N x) (dom : ξ ≤ x)
    (sn : DatedForce.Ready F S (cell σ F.base.L0/2) (factor F w cal) τ n)
    (mp : 0 ≤ ξ) (mu : ξ ≤ 1/2)
    (allow : 2*ξ + (τ+x-ξ)*(3/2) ≤ 2*ρ)

open FreeCost (ringSet)

def region (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (τ ξ q : ℝ) (n : ℕ) (U : Force σ)
    (o : Bool) := {y : Sample |
  (((n:ℝ)^2)⁻¹ ≤ radius y ∧ radius y ≤ 1) ∧
    q/cal.Cq ≤ TreeVolume.scale n (pre y.2).2 ∧
    (data F.toDensity U o y,|y.2.1|) ∈ Visit F.toDensity U (nearby F S τ n)
      (cell σ F.base.L0/2) (factor F w cal * radius y) (raw n ξ)}

variable (cost : U.cost ≤ raw n x) (xu : x ≤ 1/2)

include sn core cost xu dom mp mu allow op ord out qp in
theorem slice (pp : 0 < p) (v : ℝ) (L : Volume.Shell a₀.q) (o : Bool) :
    (volume.prod (laws w cal A v L a₀.F j)) (ringSet (region F S w cal τ ξ q n U o) p) ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+5*τ)/q) := by
  let Y := ringSet (region F S w cal τ ξ q n U o) p
  rcases Y.eq_empty_or_nonempty with z|⟨y,u⟩
  · change (volume.prod (laws w cal A v L a₀.F j)) Y ≤ _
    rw [z,measure_empty]
    exact bot_le
  have nn : 1 ≤ (n:ℝ) := by linarith [core.plain.nn]
  have np := zero_lt_one.trans_le nn
  have l : (n:ℝ)^(-(1:ℝ)) ≤ raw n ξ := Real.rpow_le_rpow_of_exponent_le nn (by linarith)
  have h : p ≤ 2 := by linarith [(show p/2 ≤ radius y from u.2.1),u.1.1.2]
  have a : raw n ξ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos nn (by linarith)
  have b := cost.trans (Real.rpow_le_one_of_one_le_of_nonpos nn (by linarith : -(1/2:ℝ)+x ≤ 0))
  have vol := DatedForce.upper (E:=Y) (o:=o) sn b pp h l a fun x i =>
    ⟨i.1.2.2.1,i.1.2.2.2.1,i.1.2.2.2.2.1,
      i.1.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left i.2.2 (ExtraReading.factor_pos ..).le),
      i.1.2.2.2.2.2.2⟩
  have c := OrdinaryCost.joint (Y:=Y) (v:=v) (L:=L) core.plain.nn core.plain.fl
    op ord out core.plain.light qp pp fun x i => ⟨i.2.1,i.1.2.1⟩
  exact (c.trans (mul_le_mul_right
    (vol.trans (price qp nn core.plain.fee.slow cost dom allow pp)) _)).trans
    (PinDensity.density_price np qp pp core.plain.light)

include sn core cost xu dom mp mu allow op ord out qp in
theorem layer (v : ℝ) (L : Volume.Shell a₀.q) (o : Bool) :
    (volume.prod (laws w cal A v L a₀.F j)) (region F S w cal τ ξ q n U o) ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+7*τ)/q) := by
  have np : 0 < (n:ℝ) := by linarith [core.plain.nn]
  apply le_trans (FreeCost.layers (Y:=region F S w cal τ ξ q n U o) _ np core.count
    (fun _ h => h.1)
    (fun p pp => slice out core op ord qp dom sn mp mu allow cost xu pp v L o))
  rw [FirstEquality.power,←ENNReal.ofReal_mul (by positivity),←mul_div_assoc,←Real.rpow_add np]
  apply le_of_eq
  ring_nf

end
end CoulombR12.ExtraCost
