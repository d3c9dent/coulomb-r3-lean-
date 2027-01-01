import CoulombR12.LoneTree.Two

/-! If no further discount is available, every weight touching the selected neighbour is small. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LoneTree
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

include z in
lemma other (m₁ : name g₁ ∈ (graphOf a₀).edgeSet)
    (adj : g₁.Adj g₂) (le : η < δ)
    (p : (obs.paths z.x).N^δ ≤ Marks.weight g₂ σ A.Tbar A.A) :
    name g₂ ∈ (graphOf a₀).edgeSet ∧
    (n:ℝ)^δ ≤ Graph.sums F.base A (labels obs.hn (obs.hc z.x)) (obs.paths z.x).t₁ (name g₂) := by
  have t := obs.first z.x
  rw [t.setup.size,←Binned.own F A obs.hn (obs.hc z.x) g₂] at p
  have h := p.trans (Incidence.physical t _)
  have g := (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast
    (show 1 < n by linarith [obs.hn]) : 1 < (n:ℝ)) le).trans_le h
  have m : (graphOf a₀).Adj g₁.left g₁.right := m₁
  have l := (graphOf a₀).edge_vert m
  have r := (graphOf a₀).edge_vert m.symm
  refine ⟨?_,h⟩
  have q : g₂.left ∈ (graphOf a₀).verts ∨ g₂.right ∈ (graphOf a₀).verts := by
    rcases adj.2 with x|x|x|x
    · exact Or.inl (x ▸ l)
    · exact Or.inr (x ▸ l)
    · exact Or.inl (x ▸ r)
    · exact Or.inr (x ▸ r)
  rcases q with a|b
  · exact PairTree.in_graph z a g₂.property.2.2 g
  unfold name at *
  rw [Sym2.eq_swap] at g ⊢
  exact PairTree.in_graph z b g₂.property.2.2.symm g


include z terms main rk in
lemma no_third (m : name g₁ ∈ (graphOf a₀).edgeSet) (ne : name g₁ ≠ name z.e)
    (h : (n:ℝ)^δ ≤ Graph.sums F.base A (labels obs.hn (obs.hc z.x)) (obs.paths z.x).t₁ (name g₁))
    (l : ¬large z j (δ+50*gap A))
    (u : Marks.weight z.e σ A.Tbar A.A ≤ (obs.paths z.x).N^(100*gap A)) :
    Marks.low g₁ σ A.Tbar A.A (100*gap A) := by
  intro f adj
  by_contra! big
  obtain ⟨a,b⟩ := other z m adj (by linarith [terms.step,terms.small,terms.tp]) big.le
  have d : name f ≠ name z.e := by
    intro e
    have x := congrArg (labels obs.hn (obs.hc z.x)) e
    rw [name,name,labels_inverse,labels_inverse] at x
    subst f
    exact big.not_ge u
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [obs.hn])
  exact l ((two z rk main terms m ne h a d b (VelocityTest.name_ne obs.hn (obs.hc z.x) adj)).trans
    (power_le nn (by linarith [terms.small,terms.tp])))

end
end CoulombR12.LoneTree
