import CoulombR12.DoubleVisit.Seen

/-! Uniform upper bounds on the pin scales and membership in the Borel return region. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DoubleVisit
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
open FreeCost (Paid Testable)
variable {g₁ g₂ : LocalEdge (obs.paths z.x)} {i₂ : Sym2 (Fin n)}
open LoneTree (Pair)
open PlainTree (mpin)
variable {j₂ : Ed a₀.q} (pair : Pair τ δ z j j₂ g₁)
    (ml : j₂ ∈ internal a₀) (ne : j ≠ j₂)
    {U₀ : Set (RoughPin × PhasePoint × RoughPin)} (mU : MeasurableSet U₀)
    {J₀ : ℕ} (abo : Volume.OrdinaryFees w F.base A n) (vl : v ≤ 1/18)
    (sz : (internal a₀).card ≤ J₀)
    (pl : Plain a₀ j)

open FixedForce (Law Funds Strong Regime)
open CoreForce (Follows)
open SignedFlight (Side)
open ExtraReading (factor)
open Marks (raw)
open VelocityPath (Controlled Smooth errorFee)
open Returns (Force growth growth_pos)
open TwinTree (Within Space Read)
open ExtraCost (tests)


open VelocityTest (Two)
open Restriction (corrected)
open PairStage (debt)
open CoulombR12.Tree (μ₀)
variable (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (co : Compatible w F.base A β k hn hc a₀)
    (cut : a₀.cut = none)
    (loss : Reduction.loss n (adjusted F A (labels hn hc)) (graphOf a₀) ≤ ρ)
    (big : w.ζ < μ₁)
    {i₁ : Sym2 (Fin n)}
open ChordReturn (scales)
open CyclePair (Margin mass)
variable (margin : Margin w A θ v τ)
    (light : Marks.weight e σ A.Tbar A.A ≤ (n:ℝ)^δ)
    (lg : PairStage.Log cal A n τ)

open VelocityTest (radExp)
open MidTree (Conditions)
open CoreForce (Follows)
open ChordReturn (Accept)
open Specification (Seat)
variable (ok₀ : Conditions F S w cal A M τ n)
    (small : Binned.Small (graphOf a₀) (mass F A obs.hn (obs.hc z.x)) δ)
    (ge : η ≤ δ)
    {g₀ : RoughPin} {R : ℝ} {U : Force σ}
    (rel₁ : Seeds.reads (Seat.zero a₀) (obs.paths z.x) (project a₀.q t₁)
      (boxScaleP0 n v) y₁)
open KeplerVolume (Sample clock)
open DatedForce (phases data)
open RelativeDate (Seen scale)
open OrdinaryCost (nearby)
attribute [local irreducible] Force.go
variable {y₀ : Sample} {r₁ r₂ r₃ r₄ : ℝ}
    (act : Restore.Actual F.base P)
    (start : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (path : Follows F P i U r₁)
    (free : Follows F P l 0 r₁)
    (stamp : pin y₀.2.1 ∈ Icc 0 P.t₁)
    (first : dist (phases o y₀).1 (history P (pin y₀.2.1) i) ≤ r₂)
    (second : dist (phases o y₀).2 (history P (pin y₀.2.1) l) ≤ r₂)
    (entry : Twice P i l (cell σ F.base.L0) r₃)
    (cool : r₁+growth F.toDensity*r₂ ≤ (n:ℝ)^(-τ))
    (room : 2*(r₁+growth F.toDensity*r₂)+r₃ ≤ q)

lemma controls (x : Sample) (nn : 1 ≤ (n:ℝ)) (lo : -1 ≤ x.2.1)
    (p₀ : ‖x.1‖ ≤ spanR F.base w.β + 1)
    (p₁ : ‖x.1+(pre x.2).2‖ ≤ spanR F.base w.β + 1) :
    ‖x.1‖ ≤ cap F w ∧ scale n x.2 ≤ cap F w := by
  have h := (TreeVolume.boundsR F.base w.β).1
  have r : spanR F.base w.β + 1 ≤ cap F w := by unfold cap; linarith
  have d : ‖(pre x.2).2‖ ≤ cap F w := by
    have z := norm_sub_le (x.1+(pre x.2).2) x.1
    rw [add_sub_cancel_left] at z
    unfold cap
    linarith only [p₀,p₁,z]
  have u : ‖x.2.2.2‖ ≤ cap F w := (norm_snd_le (pre x.2).2).trans d
  have b : |min x.2.1 0| ≤ 1 :=
    abs_le.mpr ⟨le_min lo (by norm_num),(min_le_right ..).trans zero_le_one⟩
  have c : ((n:ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ nn)
  exact ⟨p₀.trans r,max_le (max_le (c.trans (by linarith)) (max_le
    ((norm_fst_le _).trans d) ((mul_le_of_le_one_left (norm_nonneg _) b).trans u))) u⟩

include stamp first second in
lemma bounds (hn : 3 ≤ n) (bd : Binned.Bound F w A P) (lo : -1 ≤ y₀.2.1) (r : r₂ ≤ 1) :
    ‖y₀.1‖ ≤ cap F w ∧ scale n y₀.2 ≤ cap F w := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have m (i : Fin n) (x : PhasePoint) (b : dist x (history P (pin y₀.2.1) i) ≤ r₂) :
      ‖x‖ ≤ spanR F.base w.β + 1 := by
    rw [dist_eq_norm] at b
    rw [add_comm]
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add (b.trans r) (VelocityPath.bounded bd hn i stamp))
  have l₁ := m i _ first
  have l₂ := m l _ second
  cases o
  · exact controls _ nn lo l₁ l₂
  exact controls _ nn lo l₂ l₁

include act start path free stamp first second entry cool room in
lemma inside (hn : 3 ≤ n) (bd : Binned.Bound F w A P) (lo : -1 ≤ y₀.2.1)
    (date : |y₀.2.1| ≤ σ) (r : r₂ ≤ 1) (cost : U.cost ≤ scale n y₀.2) :
    y₀ ∈ PinRate.region F S U o (cell σ F.base.L0/2) (cap F w) τ q n := by
  have h := bounds stamp first second hn bd lo r
  rcases le_total q (scale n y₀.2) with g|g
  · exact Or.inr ⟨h.2,g,seen act start path free stamp first second entry cool room lo date cost⟩
  exact Or.inl ⟨mem_closedBall_zero_iff.mpr h.1,(le_max_right ..).trans g⟩

end
end CoulombR12.DoubleVisit
