import CoulombR12.ExtraCost.Set

/-! Only the common endpoint can carry the prescribed force. Terminality controls all neighbours of the other endpoint. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MidTree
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
variable {i₃ i₄ i₅ : Fin n} {U₁ : Force σ}
    (fast : (obs.paths z.x).N^(-50*gap A) ≤ g₁.initialScale)
    (mid : δ ≤ 1-100*μ₁)
    (rule : Law σ n δ τ)
    (slot : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H
      (single F A a₀ obs.hn (obs.hc z.x) j₂))
    (vel : z.e.initialScale ∈ Icc q (2*q))
    (viewed : Seeds.reads (IntervalTree.seat a₀ (pin (project a₀.q t₁ j)))
      (obs.paths z.x) (project a₀.q t₁) (boxScaleP0 n v) y₁)
attribute [local irreducible] Force.go

lemma link (adj : e.Adj f) : ∃ i l j, Side e i l ∧ Side f i j := by
  rcases adj.2 with a|a|a|a
  · exact ⟨e.left,e.right,f.right,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨a,rfl⟩⟩
  · exact ⟨e.left,e.right,f.left,Or.inl ⟨rfl,rfl⟩,Or.inr ⟨a,rfl⟩⟩
  · exact ⟨e.right,e.left,f.right,Or.inr ⟨rfl,rfl⟩,Or.inl ⟨a,rfl⟩⟩
  exact ⟨e.right,e.left,f.left,Or.inr ⟨rfl,rfl⟩,Or.inr ⟨a,rfl⟩⟩

lemma key (a : Side e i l) : name e = s(i,l) := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact Sym2.eq_swap

lemma different (adj : e.Adj f) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (a : Side e i l) (b : Side f i i₃) (i₄ : Fin n) : s(l,i₄) ≠ name f := by
  intro h
  rw [key b] at h
  rcases Sym2.eq_iff.mp h with y|y
  · exact a.ne y.1.symm
  exact VelocityTest.name_ne hn hc adj (by rw [key a,key b,y.1])

include z info in
lemma ordinary (a : Side z.e i l) (b : Side g₁ i i₃) (adj : z.e.Adj g₁)
    (sp : Sparse F A a₀ obs.hn (obs.hc z.x) (name g₁) χ α₀)
    (low : η ≤ χ) (j₀ : Fin n) (diff : l ≠ j₀) :
    bulkWeight (obs.paths z.x) F.base.T A.A l j₀ ≤ (n:ℝ)^χ := by
  have tr := obs.first z.x
  have f := different adj obs.hn (obs.hc z.x) a b j₀
  have k := z.st.mem
  rw [key a] at k
  have m : (graphOf a₀).Adj i l := k
  have y := (graphOf a₀).edge_vert m.symm
  rw [Graph.reads tr.setup.toSetup (B:=F.base) tr.first.mem.2 A obs.hn (obs.hc z.x) _ _ diff]
  refine (Incidence.physical tr _).trans ?_
  by_cases h : (n:ℝ)^η < Graph.sums F.base A (labels obs.hn (obs.hc z.x))
      (obs.paths z.x).t₁ s(l,j₀)
  · exact sp.small _ (PairTree.in_graph z y diff h) f
  exact (le_of_not_gt h).trans (Real.rpow_le_rpow_of_exponent_le info.sizes.nn low)

end
end CoulombR12.MidTree
