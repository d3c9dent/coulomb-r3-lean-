import CoulombR12.CyclePair.Inverse

/-! A finite grid for every graph, distinguishing a unique large edge from two large edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CyclePair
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

def charge (F : FlowData a σ) (A : Graph.Settings) (a₀ : Route w H) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) :=
  corrected F.base A a₀.q a₀.F (internal a₀) hn hc

def mass (F : FlowData a σ) (A : Graph.Settings) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) :=
  Graph.sums F.base A (labels hn hc) P.t₁

def Twin (F : FlowData a σ) (A : Graph.Settings) (a₀ : Route w H) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (ρ τ δ : ℝ) :=
  μ₁ ≤ δ ∧ δ ≤ 1-μ₁/2 ∧ Binned.Small (graphOf a₀) (mass F A hn hc) (δ+τ) ∧
    charge F A a₀ hn hc ≤ power n (ρ-(δ+μ₁))

def Only (F : FlowData a σ) (A : Graph.Settings) (a₀ : Route w H) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (ρ : ℝ) (j : Ed a₀.q) :=
  j ∈ internal a₀ ∧ (n:ℝ)^μ₀ ≤ mass F A hn hc (label a₀.q j) ∧
    (∀ i ∈ (graphOf a₀).edgeSet, i ≠ label a₀.q j → mass F A hn hc i ≤ (n:ℝ)^μ₁) ∧
    (∀ δ, μ₁ ≤ δ → (n:ℝ)^δ ≤ mass F A hn hc (label a₀.q j) →
      charge F A a₀ hn hc ≤ power n (ρ-δ))

def Alternative (F : FlowData a σ) (A : Graph.Settings) (a₀ : Route w H) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (ρ τ : ℝ) :=
  (Binned.Small (graphOf a₀) (mass F A hn hc) μ₀ ∧ charge F A a₀ hn hc ≤ power n ρ) ∨
    charge F A a₀ hn hc ≤ power n (ρ-(1+μ₁/2)) ∨
    (∃ i : Index τ, Twin F A a₀ hn hc ρ τ (level τ i)) ∨
      ∃ j, Only F A a₀ hn hc ρ j

lemma rates : 2*μ₁ ≤ μ₀ ∧ μ₀ < 1-μ₁/2 := by
  norm_num [μ₀,μ₁,Tree.d₀,Fan.η]

include tr co cut caps loss big in
theorem split (tp : 0 < τ) (ts : τ ≤ μ₁) : Alternative F A a₀ hn hc ρ τ := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have mp := IntervalChord.scale.1
  have l : μ₁ ≤ μ₀ := by linarith [rates.1]
  by_cases low : Binned.Small (graphOf a₀) (mass F A hn hc) μ₀
  · exact .inl ⟨low,basic tr co loss⟩
  right
  unfold Binned.Small at low
  push Not at low
  obtain ⟨i,m,q⟩ := low
  by_cases y : Two (graphOf a₀) (mass F A hn hc) ((n:ℝ)^μ₁)
  · let p : ℝ → Prop := fun x => ∃ j ∈ (graphOf a₀).edgeSet, (n:ℝ)^x ≤ mass F A hn hc j
    by_cases heavy : p (1-μ₁/2)
    · obtain ⟨j,a,b'⟩ := heavy
      left
      rw [show 1+μ₁/2 = 1-μ₁/2+μ₁ by ring]
      exact two tr caps co cut loss big (l.trans rates.2.le) a b' y
    obtain ⟨r,⟨j,a,b'⟩,u⟩ := PeakTree.grid tp p
      ⟨i,m,(Real.rpow_le_rpow_of_exponent_le nn.le (mp.le.trans l)).trans q.le⟩
    have up : level τ r < 1-μ₁/2 := lt_of_not_ge fun v =>
      heavy ⟨j,a,(Real.rpow_le_rpow_of_exponent_le nn.le v).trans b'⟩
    have v := u (by linarith)
    have d₀ : μ₁ ≤ level τ r := le_of_not_gt fun h =>
      v ⟨i,m,(Real.rpow_le_rpow_of_exponent_le nn.le (by linarith [rates.1])).trans q.le⟩
    exact .inr (.inl ⟨r,d₀,up.le,fun o g => le_of_not_ge (fun h => v ⟨o,g,h⟩),
      two tr caps co cut loss big d₀ a b' y⟩)
  obtain ⟨j,v,u⟩ := Flight.prefer tr co cut (big.trans_le l) m q.le
  have g := (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp v).2
  rw [keptSet,←Chords.inside_image] at v
  obtain ⟨l₀,w₀,rfl⟩ := Finset.mem_image.mp v
  refine .inr (.inr ⟨l₀,w₀,u,fun h z h₀ => le_of_not_ge fun t => ?_,
    fun δ p b' => one tr caps co cut loss (big.trans_le p) g b'⟩)
  exact y ⟨h,z,_,g,h₀,t,(Real.rpow_le_rpow_of_exponent_le nn.le l).trans u⟩

end
end CoulombR12.CyclePair
