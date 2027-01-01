import CoulombR12.Flight.Tree

/-! Physical and marked weights pay the seed loss, including all 302 edges. -/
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

def floors : ℝ := 604 * α₀

def cost (w : Coordinates.Range) : ℝ := floors + 400*((w.g:ℝ)+1)^3*w.α

def adjusted (F : FlowData a T) (A : Graph.Settings)
    (l : Sym2 (Fin n) → LocalEdge B) (j : Sym2 (Fin n)) :=
  if Marks.marked F.base A.ψ (l j) then Graph.budget F.base A.ψ (l j) else Graph.values F.base A l j

lemma peak (hh : Graph.Setup B) (j : LocalEdge B) (m : Marks.marked F.base A.ψ j) :
    1 ≤ Graph.budget F.base A.ψ j := by
  have b := Pruning.peak_lower hh m
  rw [Graph.total,ite_eq_left m] at b
  exact (Real.one_le_rpow (by linarith [hh.n₃])
    (by linarith [A.pp,Pruning.factor_lower F.base A])).trans b

include h

lemma along (j : Sym2 (Fin n)) :
    Graph.values F.base A (labels hn hc) j ≤ adjusted F A (labels hn hc) j ∧
    adjusted F A (labels hn hc) j ≤ Graph.sums F.base A (labels hn hc) B.t₁ j := by
  unfold adjusted
  split
  · next y =>
    have r := Incidence.physical h j
    rw [Graph.sums,Graph.total,ite_eq_left y] at r ⊢
    exact ⟨r,le_rfl⟩
  exact ⟨le_rfl,Incidence.physical h _⟩

include tr

theorem base_pay (cn : 0 ≤ χ) (j : Sym2 (Fin n)) (m : j ∈ J.edgeSet) :
    (n:ℝ)^(-(2*α₀)) ≤ adjusted F A (labels hn hc) j := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases a : j = e
  · subst j
    exact (Real.rpow_le_rpow_of_exponent_le nn (by norm_num [α₀];linarith : -(2*α₀) ≤ χ)).trans
      (tr.heavy.trans (along h _).1)
  rcases tr.others j m a with y|y
  · rw [adjusted,ite_eq_left y]
    exact (Real.rpow_le_one_of_one_le_of_nonpos nn (by norm_num [α₀])).trans
      (peak h.setup.toSetup _ y)
  rw [←neg_mul]
  exact y.trans (along h _).1

theorem start_pay (cn : 0 ≤ χ) (j : Sym2 (Fin n)) (m : j ∈ J.edgeSet) :
    (n:ℝ)^(-(2*α₀)) ≤ Graph.sums F.base A (labels hn hc) B.t₁ j :=
  (base_pay h tr cn _ m).trans (along h _).2

theorem loss_bound (cn : 0 ≤ χ) :
    Reduction.loss n (Graph.sums F.base A (labels hn hc) B.t₁) J ≤ floors := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have q := sparse_loss nn (by norm_num [α₀] : 0 ≤ 2*α₀)
    (w:=Graph.sums F.base A (labels hn hc) B.t₁) (Reduction.edges J)
    (fun j p => start_pay h tr cn j ((Set.Finite.mem_toFinset _).mp p))
    ((Finset.card_filter_le ..).trans ((card_edges J).le.trans tr.size))
  unfold Reduction.loss floors;push_cast at q;linarith

theorem seed (cn : 0 ≤ χ) (m : 300 ≤ k) :
    Reduction.Seed n (Graph.sums F.base A (labels hn hc) B.t₁) k J := by
  refine ⟨tr.conn,fun _ j => h.setup.toSetup.total_pos _ _ _ ⟨h.pos.le,le_rfl⟩,
    tr.size.trans (by omega),(loss_bound h tr cn).trans ?_⟩
  norm_num [floors,α₀]

end
end CoulombR12.Flight
