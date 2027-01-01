import CoulombR12.FreeCost.Paid

/-! Retain both discounted inverses when a second large ordinary edge is present. -/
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

include z terms in
lemma price_of (m : i₀ ∈ (graphOf a₀).edgeSet) (ne : i₀ ≠ name z.e)
    (h : (n:ℝ)^δ ≤ Graph.sums F.base A (labels obs.hn (obs.hc z.x)) (obs.paths z.x).t₁ i₀) :
    (n:ℝ)^δ ≤ adjusted F A (labels obs.hn (obs.hc z.x)) i₀ := by
  have y : i₀ ∉ z.I.edgeSet := by
    intro b
    have l : i₀ ∈ Reduction.edges z.I := (Set.Finite.mem_toFinset _).mpr b
    simp [z.st.one,ne] at l
  rw [Flight.grown (obs.first z.x) z.st.gr terms.caps terms.ep _ m y]
  exact h

include z terms rk main in
theorem two (m : i₀ ∈ (graphOf a₀).edgeSet) (ne : i₀ ≠ name z.e)
    (h : (n:ℝ)^δ ≤ Graph.sums F.base A (labels obs.hn (obs.hc z.x)) (obs.paths z.x).t₁ i₀)
    (m' : i₂ ∈ (graphOf a₀).edgeSet) (ne' : i₂ ≠ name z.e)
    (l : (n:ℝ)^γ ≤ Graph.sums F.base A (labels obs.hn (obs.hc z.x)) (obs.paths z.x).t₁ i₂)
    (diff : i₀ ≠ i₂) : large z j (δ+γ) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by linarith [obs.hn])
  let B := (Reduction.edges (graphOf a₀)).erase (name z.e)
  have c : i₀ ∈ B := Finset.mem_erase.mpr ⟨ne,(Set.Finite.mem_toFinset _).mpr m⟩
  have r : i₂ ∈ B.erase i₀ := Finset.mem_erase.mpr ⟨diff.symm,
    Finset.mem_erase.mpr ⟨ne',(Set.Finite.mem_toFinset _).mpr m'⟩⟩
  rw [large,MarkCost.rest_eq (obs.first z.x) z.co,WindowTest.all_kept (a:=a₀) rk,main,
    FirstEquality.power,Real.rpow_neg p.le,Real.rpow_add p,mul_inv]
  apply ENNReal.ofReal_le_ofReal
  change (∏ i ∈ B, (adjusted F A (labels obs.hn (obs.hc z.x)) i)⁻¹) ≤ _
  rw [←Finset.mul_prod_erase _ _ c,←Finset.mul_prod_erase _ _ r]
  have q := price_of z terms m ne h
  have u := price_of z terms m' ne' l
  have b := (Real.rpow_pos_of_pos p _).trans_le u
  refine mul_le_mul (inv_anti₀ (Real.rpow_pos_of_pos p _) q)
    ((mul_le_of_le_one_right (inv_nonneg.mpr b.le)
      (PairTree.product terms.ep terms.caps z rk _
        ((Finset.erase_subset ..).trans (Finset.erase_subset ..)))).trans
      (inv_anti₀ (Real.rpow_pos_of_pos p _) u))
    ?_ (by positivity)
  exact mul_nonneg (inv_nonneg.mpr b.le)
    (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (adjusted_pos (obs.first z.x) _).le)

end
end CoulombR12.LoneTree
