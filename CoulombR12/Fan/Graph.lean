import CoulombR12.Fan.Theorem
import CoulombR3.Section3.CoarseFan

/-! Transport to the actual ATG list-of-vertices packing theorem, including the closed paths of length at least three. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


variable {P : GroupSystem n} {D₀ : ℝ}
open CoulombR12.Exceptional.Application

open Passages CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x₀ : Free n} {W₀ : Monitor.Targets}
    {Z₀' : ℝ} {Λ : Finset ℝ} {u₀ : Graph.Settings} {r₁ : Coordinates.Range}

open Sync
variable {e₀ : LocalEdge P}

open CoulombR3.Section3.Stop (Decay)
variable {w₁ : Weights} {S : Threshold w₁ (Initial.law F.extended)}
    {w₀ : ℕ → Monitor.Targets} {J₀ : ℕ → Set PhasePoint}

open SimpleGraph

def graph (F : FlowData a T) (u : Graph.Settings) (P : GroupSystem n) (y : Sample n) :
    SimpleGraph (Fin n) where
  Adj := present (effective F u P y)
  symm := ⟨fun _ _ h => h.flip (symmetric F u P y)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma adjacency (h : 1 ≤ (n:ℝ)) : (graph F u₀ P y₀).Adj i j ↔
    i ≠ j ∧ (tag F u₀.ψ y₀ i j ∨ (n:ℝ)^(-α₀) ≤ bulkWeight P T u₀.A i j) :=
  criterion h

theorem Few.bound (q : Few F u₀ y₀ P k) : FanPathBound (graph F u₀ P y₀) k := by
  intro x y j hj U paths dis
  let l := U.equivFin.symm
  have hit (i : Fin U.card) := path_to_fan hj (paths _ (l i).property).1 (paths _ (l i).property).2
  choose v t using hit
  refine q x y U.card v ?_ (fun i => ⟨(t i).1.1,(t i).1.2,(t i).2.1,fun a => ((t i).2.2.2 a).2⟩)
  intro i k hik a ha b hb he
  have hne : (l i).val ≠ (l k).val := fun e => hik (l.injective (Subtype.ext e))
  apply Finset.disjoint_left.mp (dis (l i).property (l k).property hne) ((t i).2.2.1 a ha)
  exact he.symm ▸ (t k).2.2.1 b hb

theorem Few.restrict {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (q : Few F u₀ y₀ P k) (f : G →g graph F u₀ P y₀) (inj : Injective f) :
    FanPathBound G k := TreeVolume.restrict_fan f inj q.bound

end
end CoulombR12.Fan
