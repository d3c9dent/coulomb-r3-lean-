import CoulombR12.HardTree.Issue

/-! Sum the ordinary terminal estimates over the possible ordered pairs. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.HardTree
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
open OtherEdge (Extra area)
open Admission (witnesses extract)
open ChordFlight (mem idx_ne)
open VelocityTest (code)
open Interior (innerLaw)
open ChordSection (roots)
variable (lag : 2*FineGate.delay n ≤ cell σ F.base.L0)
    (hard : 1-100*μ₁ ≤ δ) {mount : Anchor.Mount a₀} {u₀ : a₀.J.verts}
    (free : mount.free u₀)
    {T₁ : Set (X × Pins.Times n)} {mT : MeasurableSet T₁}
    (ad : Eligible obs cal d M ε k (b+1) a₀ false mT)
    (more : T₁ ⊆ area obs d M ε η μ₁ k (b+1) mount u₀)

def cost (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings) (k : ℕ) (η : ℝ) :=
  (lim w.g k η:ℝ≥0∞) ^ 2 * fixed F w A k η

lemma finite (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings)
    (k : ℕ) (η : ℝ) : cost w F A k η ≠ ⊤ :=
  ENNReal.mul_ne_top (by finiteness) (fixed_finite _ _ _ _ _)

include info pay empty terms core lag in
theorem all :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b (cost w F A k η) U ∧
      ∀ (z : Entry obs ε η k a₀) (j l : Ed a₀.q), High τ z j l → z.done d M v b U := by
  by_cases ex : Nonempty (Entry obs ε η k a₀)
  · obtain ⟨z⟩ := ex
    let I := ↥(internal a₀) × ↥(internal a₀)
    let haveIt (i : I) := ∃ y : Entry obs ε η k a₀, High τ y i.1.val i.2.val
    let useIt (i : I) (U : Set (Test a₀)) :=
      ∀ y : Entry obs ε η k a₀, High τ y i.1.val i.2.val → y.done d M v b U
    have g (i : I) (p : haveIt i) :
        ∃ U, Issued obs M ε Z v C θ η k b (fixed F w A k η) U ∧ useIt i U := by
      obtain ⟨h,e⟩ := ChordFlight.mount i.2.property
      have r (x : Entry obs ε η k a₀) (a : High τ x i.1.val i.2.val) :
          h.free (OtherEdge.tip h i.1) ∧ Meets x h (OtherEdge.tip h i.1) := by
        rw [←e] at a
        exact useful x info pay empty terms core lag a
      obtain ⟨x,a⟩ := p
      have hd := (r x a).1
      obtain ⟨_,_,y,_⟩ := a
      obtain ⟨V,c,f⟩ := issue x info pay empty y.tree terms hd
      exact ⟨V,c,fun x a => f x (r x a).2⟩
    have size : (Fintype.card I:ℝ≥0∞) * fixed F w A k η ≤ cost w F A k η := by
      unfold I
      rw [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,cost,sq]
      have p : ((internal a₀).card:ℝ≥0∞) ≤ ↑(lim w.g k η) := Nat.cast_le.mpr (Seeds.size z.act.small)
      exact mul_le_mul_left (mul_le_mul' p p) _
    obtain ⟨U,c,_,f⟩ := IntervalPool.alternatives pay useIt haveIt g size
    refine ⟨U,c,?_⟩
    intro x j l h
    obtain ⟨δ,y,a,b⟩ := h
    obtain ⟨V,s,t⟩ := f (⟨j,a.mj⟩,⟨l,a.ml⟩) ⟨x,δ,y,a,b⟩
    exact x.extend (t x ⟨δ,y,a,b⟩) s
  obtain ⟨u,h⟩ := IntervalPool.idle pay a₀ θ
  exact ⟨{u},h.more bot_le,fun z => (ex ⟨z⟩).elim⟩

end
end CoulombR12.HardTree
