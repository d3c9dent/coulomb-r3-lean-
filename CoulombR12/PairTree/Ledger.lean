import CoulombR12.OtherEdge.Combine

/-! For a tree grown from one edge no loss is charged on any of the new edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairTree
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
variable (z : Entry obs ε η k a₀) (rk : graphNullity (graphOf a₀).coe = 0)
    (main : label a₀.q j = name z.e)
    (atM : AtMark z j) {i₀ : Sym2 (Fin n)}

include atM in
lemma tag : tagged a₀.F a₀.q j := (Finset.mem_filter.mp atM.2.2.has).2

include atM in
lemma named : label a₀.q j = name z.e := by
  by_contra h₀
  have off := atM.2.2.sparse.ordinary _ z.st.mem (Ne.symm h₀)
  rw [name,labels_inverse] at off
  exact off atM.2.1

include rk ep caps in
lemma fresh_edge (i : Sym2 (Fin n)) (m : i ∈ (graphOf a₀).edgeSet) (h : i ≠ name z.e) :
    1 ≤ adjusted F A (labels obs.hn (obs.hc z.x)) i := by
  have no : i ∉ z.I.edgeSet := by
    intro a
    have v : i ∈ Reduction.edges z.I := (Set.Finite.mem_toFinset _).mpr a
    simp [z.st.one,h] at v
  rw [Flight.grown (obs.first z.x) z.st.gr caps ep i m no]
  rw [Spread.rank_formula z.st.gr.done.2.2.2.1] at rk
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by linarith [obs.hn])
  exact (WindowTest.fresh nn ep w.ha z.conn z.st.gr.done.1 i m no).2 rk

include rk ep caps in
lemma product (S₀ : Finset (Sym2 (Fin n)))
    (sub : S₀ ⊆ (Reduction.edges (graphOf a₀)).erase (name z.e)) :
    (∏ i ∈ S₀, (adjusted F A (labels obs.hn (obs.hc z.x)) i)⁻¹) ≤ 1 := by
  refine Finset.prod_le_one₀ (fun i _ => inv_nonneg.mpr (adjusted_pos (obs.first z.x) _).le)
    (fun i m => ?_)
  obtain ⟨d,h⟩ := Finset.mem_erase.mp (sub m)
  exact inv_le_one_of_one_le₀ (fresh_edge ep caps z rk i ((Set.Finite.mem_toFinset _).mp h) d)

include rk ep caps main in
theorem rest_one : MarkCost.rest F.base A a₀ j obs.hn (obs.hc z.x) ≤ 1 := by
  rw [MarkCost.rest_eq (obs.first z.x) z.co,WindowTest.all_kept (a:=a₀) rk,main]
  exact ENNReal.ofReal_le_one.mpr (product ep caps z rk _ Finset.Subset.rfl)

include rk ep caps main in
theorem rebate (m : i₀ ∈ (graphOf a₀).edgeSet) (ne : i₀ ≠ name z.e)
    (q : (n:ℝ)^δ ≤ Graph.sums F.base A (labels obs.hn (obs.hc z.x)) (obs.paths z.x).t₁ i₀) :
    MarkCost.rest F.base A a₀ j obs.hn (obs.hc z.x) ≤ power n (-δ) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by linarith [obs.hn])
  have y : i₀ ∉ z.I.edgeSet := by
    intro h
    have m : i₀ ∈ Reduction.edges z.I := (Set.Finite.mem_toFinset _).mpr h
    simp [z.st.one,ne] at m
  rw [←Flight.grown (obs.first z.x) z.st.gr caps ep _ m y] at q
  let B := (Reduction.edges (graphOf a₀)).erase (name z.e)
  have c : i₀ ∈ B := Finset.mem_erase.mpr ⟨ne,(Set.Finite.mem_toFinset _).mpr m⟩
  rw [MarkCost.rest_eq (obs.first z.x) z.co,WindowTest.all_kept (a:=a₀) rk,main,FirstEquality.power,Real.rpow_neg p.le]
  apply ENNReal.ofReal_le_ofReal
  change (∏ i ∈ B, (adjusted F A (labels obs.hn (obs.hc z.x)) i)⁻¹) ≤ _
  rw [← Finset.mul_prod_erase _ _ c]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (adjusted_pos (obs.first z.x) _).le)
    (product ep caps z rk _ (Finset.erase_subset ..))).trans (inv_anti₀ (Real.rpow_pos_of_pos p _) q)

end
end CoulombR12.PairTree
