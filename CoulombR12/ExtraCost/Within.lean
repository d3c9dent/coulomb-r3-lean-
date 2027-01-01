import CoulombR12.ExtraCost.Set

/-! Integrate the conditioning neighbour. Its remaining mass is uniformly bounded on all shells. -/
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

open TwinTree (Space Within)
open FixedForce (Law Funds)
variable (rule : Law σ n δ τ)
    {j₂ : Ed a₀.q} (ml : j₂ ∈ internal a₀)
    (cap : 8*Volume.ceiling w F.base A ≤ (n:ℝ)^τ)
    (margin : 2*ρ+13*τ+10*θ ≤ -25*gap A+δ)
    (costs : ∀ i, (rule.force i).cost ≤ raw n x) (xu : x ≤ 1/2)

include z empty info vp core sn cap costs xu dom mp mu allow qp mj ml rk in
lemma integrated (L : Volume.Shell a₀.q) :
    ((laws w cal A v L a₀.F j₂).prod (volume.prod (laws w cal A v L a₀.F j)))
        (tests rule F S cal A v ξ q a₀ j) ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+9*τ)/q) := by
  have o := clear z empty ml
  have f : laws w cal A v L a₀.F j₂ univ ≤ ENNReal.ofReal (Volume.ceiling w F.base A) := by
    rw [Volume.price_eq _ _ _ _ _ _ _ o.2.1,ite_eq_right o.1,one_smul]
    exact (info.ready.fees.control _ vp info.ready.hi _).mass
  have g := clear z empty mj
  have m := mass_bound (a₀:=a₀) (j:=j) (F:=F) (S:=S) (cal:=cal) (A:=A) (v:=v)
    (ξ:=ξ) (q:=q) rule (μ:=volume.prod (laws w cal A v L a₀.F j)) f
    (L₀:=ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+7*τ)/q))
  have np := zero_lt_one.trans_le info.sizes.nn
  have step : (8:ℝ≥0∞) * ENNReal.ofReal (Volume.ceiling w F.base A) ≤ power n τ := by
    apply le_trans _ (ENNReal.ofReal_le_ofReal cap)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  have y : power n τ * ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+7*τ)/q) ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+9*τ)/q) := by
    rw [FirstEquality.power,←ENNReal.ofReal_mul (by positivity),←mul_div_assoc,←Real.rpow_add np]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le info.sizes.nn (by linarith [core.plain.tp])) qp.le)
  refine le_trans (m ?_) ((mul_le_mul_left step _).trans y)
  intro r p
  rw [PlainTest.same z empty mj]
  have h : (chosen rule r p).cost ≤ raw n x := by
    rw [chosen,CoreForce.orient_cost];exact costs _
  exact layer g.2.1 core g.1 (IntervalTree.forest mj rk) qp dom sn mp mu allow h xu v L _

include z empty info vp core sn cap costs xu dom mp mu allow qp mj ml rk margin in
theorem within :
    Within a₀ j j₂ F cal A θ v (PlainPrice.bill n q (-25*gap A) τ δ)
      (power n (-(2*τ))) (tests rule F S cal A v ξ q a₀ j) := by
  intro L
  rw [CrudeMark.target _ _ rk]
  exact (mul_le_mul_right (integrated z info empty mj rk vp core qp dom sn mp mu allow
    rule ml cap costs xu L) _).trans (PlainPrice.price info.sizes.nn qp margin)

end
end CoulombR12.ExtraCost
