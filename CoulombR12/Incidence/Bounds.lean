import CoulombR12.Incidence.Path
import CoulombR12.Fan.Graph

/-! Two different lower bounds from a present edge. Graph weights suffice in a small tree, while an unmarked launch test needs the physical weight. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Incidence
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}

variable {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
    {σ : V → Fin n} {P₀ : SimpleGraph V} {b : Frame V a T}
    {w : Targets} {l : Sym2 (Fin n)}
    (h : Stopped F r₁ u₀ D₀ Z Λ w hn hc x)

include h

lemma physical (e : Sym2 (Fin n)) :
    Graph.values F.base u₀ (labels hn hc) e ≤
      Graph.sums F.base u₀ (labels hn hc) B.t₁ e :=
  h.setup.toSetup.physical h.past.tests _

lemma mass (e : Sym2 (Fin n)) :
    Graph.realMass F.base u₀ (labels hn hc e) B.t₁ = Graph.values F.base u₀ (labels hn hc) e :=
  h.setup.toSetup.real_end _ _ _

lemma present (p : l ∈ (Fan.graph F u₀ B x.val).edgeSet) :
    (n:ℝ)^(-2*Monitor.α₀) ≤ Graph.sums F.base u₀ (labels hn hc) B.t₁ l ∧
    (Marks.marked F.base u₀.ψ (labels hn hc l) ∨
      B.N^(-2*Monitor.α₀) < Graph.realMass F.base u₀ (labels hn hc l) B.t₁) := by
  have a : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have e : Monitor.α₀ = Fan.α₀ := by norm_num [Fan.α₀,Fan.β₀,Fan.γ₀,Monitor.α₀]
  have lt : (n:ℝ)^(-2*Monitor.α₀) < (n:ℝ)^(-Fan.α₀) := by
    apply Real.rpow_lt_rpow_of_exponent_lt a
    rw [←e]
    norm_num [Monitor.α₀]
  induction l using Sym2.inductionOn with
  | _ i j =>
    have u : Fan.present (Fan.effective F u₀ B x.val) i j := p
    have m := Fan.reads (F:=F) h.orbit h.setup.toSetup u₀ hn hc i j u.1
    have k := lt.trans_le (u.2.trans_eq m)
    refine ⟨k.le.trans (Fan.compare (F:=F) h.past.tests (labels hn hc) _),?_⟩
    rw [h.setup.size,mass h]
    by_cases s : Marks.marked F.base u₀.ψ (labels hn hc s(i,j))
    · exact Or.inl s
    right
    change (n:ℝ)^(-2*Monitor.α₀) < (if Marks.marked F.base u₀.ψ (labels hn hc s(i,j))
      then max 1 (Graph.values F.base u₀ (labels hn hc) s(i,j)) else
        Graph.values F.base u₀ (labels hn hc) s(i,j)) at k
    rwa [ite_eq_right s] at k

end
end CoulombR12.Incidence
