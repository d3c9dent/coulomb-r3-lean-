import CoulombR12.Flight.Seed

/-! No new boosted edge is added. The exact growth surcharge also controls the adjusted weights. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Flight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open CoulombR3.Section3.Stop (Decay)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
variable {z : PhasePoint} {X₀ : Set (State n)}
    {x₁ : X} {K : Set PhasePoint}
open Restoration (R Rp)
variable {p : ℝ} {E : Set PhasePoint} {x₀ : PhasePoint}
open SimpleGraph
variable {J : (⊤ : SimpleGraph (Fin n)).Subgraph} {e : Sym2 (Fin n)}
  {l : Sym2 (Fin n) → LocalEdge B}
open Reduction
variable {I I₀ J₀ : Full n} {η : ℝ}
    (h : Stopped F w A D Z Λ w₀ hn hc x)
    (tr : Tree F A (labels hn hc) i χ J e)
variable {f : Sym2 (Fin n) → ℝ}
  (q : Seeds.Grown w F.base A β η k (labels hn hc) J J₀)
  (caps : 4*w.α < min A.κ (10*A.a))
  (ep : 0 < η)

include ep in
lemma increase (nn : 1 ≤ (n:ℝ))
    (path : Relation.ReflTransGen (Reduction.Move n η w.α β f w.g k) I J₀) :
    ∀ u ∈ J₀.edgeSet, u ∉ I.edgeSet → (n:ℝ)^(-(4*w.α)) ≤ f u := by
  induction path with
  | refl => exact fun _ a b => (b a).elim
  | @tail L D _ step ih =>
    intro u z y
    by_cases a : u ∈ L.edgeSet
    · exact ih u a y
    rcases step with ⟨x,_,v,t,_,m,rfl⟩|⟨_,_,_,_,m,_⟩
    · have r : (n:ℝ)^(-(4*w.α)) ≤ (n:ℝ)^η :=
        Real.rpow_le_rpow_of_exponent_le nn (by linarith [w.ha])
      have c : u ∈ L.edgeSet ∪ {s(x,v)} := by
        simpa only [Subgraph.edgeSet_sup,edgeSet_subgraphOfAdj] using z
      rw [show u = s(x,v) from c.resolve_left a]
      exact r.trans m.le
    refine m u ?_
    let : DecidableEq (Fin n) := fun i j => Classical.propDecidable (i=j)
    rw [Finset.mem_sdiff]
    exact ⟨(Set.Finite.mem_toFinset _).mpr z,
      fun v => a ((Set.Finite.mem_toFinset _).mp v)⟩

include h caps in
lemma no_gain (j : Sym2 (Fin n))
    (big : (n:ℝ)^(-(4*w.α)) ≤ Graph.sums F.base A (labels hn hc) B.t₁ j) :
    adjusted F A (labels hn hc) j = Graph.sums F.base A (labels hn hc) B.t₁ j := by
  unfold Graph.sums adjusted
  split
  · next m => rw [Graph.total,ite_eq_left m]
  next off =>
    rw [←h.setup.size] at big
    exact ((h.setup.toSetup.fixed off big caps).trans (h.setup.toSetup.real_end _ _ _)).symm

include h q ep caps in
theorem grown (j : Sym2 (Fin n)) (m : j ∈ J₀.edgeSet) (y : j ∉ J.edgeSet) :
    adjusted F A (labels hn hc) j = Graph.sums F.base A (labels hn hc) B.t₁ j :=
  no_gain h caps j (increase ep (by exact_mod_cast (show 1 ≤ n by omega)) q.done.1 j m y)

include h q tr ep caps in
theorem extended (cn : 0 ≤ χ) :
    Reduction.loss n (adjusted F A (labels hn hc)) J₀ ≤ cost w := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have sub := mono_edges q.done.2.2.1
  have l₁ : Reduction.loss n (adjusted F A (labels hn hc)) J ≤ floors := by
    have p := sparse_loss nn (by norm_num [α₀] : 0 ≤ 2*α₀)
      (w:=adjusted F A (labels hn hc)) (Reduction.edges J)
      (fun j u => base_pay h tr cn j ((Set.Finite.mem_toFinset _).mp u))
      ((Finset.card_filter_le ..).trans ((card_edges J).le.trans tr.size))
    unfold Reduction.loss floors;push_cast at p;linarith
  have l₂ : ∑ j ∈ Reduction.edges J₀ \ Reduction.edges J,
      negContrib n (adjusted F A (labels hn hc)) j ≤ 400*((w.g:ℝ)+1)^3*w.α := by
    refine le_trans (le_of_eq (Finset.sum_congr (g:=negContrib n
      (Graph.sums F.base A (labels hn hc) B.t₁)) rfl (fun j u => ?_))) ?_
    · obtain ⟨m,y⟩ := Finset.mem_sdiff.mp u
      rw [negContrib,negContrib,grown h q caps ep _ ((Set.Finite.mem_toFinset _).mp m)
        (fun v => y ((Set.Finite.mem_toFinset _).mpr v))]
    rw [Finset.sum_sdiff_eq_sub sub,sub_le_iff_le_add',←Reduction.loss,←Reduction.loss]
    exact q.done.2.2.2.2.2
  rw [Finset.sum_sdiff_eq_sub sub,sub_le_iff_le_add',←Reduction.loss,←Reduction.loss] at l₂
  exact l₂.trans (add_le_add_left l₁ _)

end
end CoulombR12.Flight
