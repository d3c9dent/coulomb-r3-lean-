import CoulombR12.Incidence.Bounds
import CoulombR12.Incidence.Exponents

/-! Uniqueness of the hard edge on any 302-edge tree whose remaining edges satisfy the weaker launch threshold. -/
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
variable {e₁ e₂ : Sym2 (Fin n)} {j₁ j₂ : Sym2 V} {J : SimpleGraph V} {q : Sym2 V}

def Hard (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (l : Sym2 (Fin n)) :=
  (n:ℝ)^(7/10:ℝ) < Graph.values F.base u₀ (labels hn hc) l

def Huge (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (l : Sym2 (Fin n)) :=
  (n:ℝ)^(1-Monitor.h₀) < Graph.values F.base u₀ (labels hn hc) l

lemma Huge.hard (e : Huge F u₀ hn hc l) : Hard F u₀ hn hc l := by
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (Real.rpow_le_rpow_of_exponent_le a
    (by norm_num [Monitor.h₀] : (7/10:ℝ) ≤ 1-Monitor.h₀)).trans_lt e

include h

lemma lower (e : Hard F u₀ hn hc l) :
    (n:ℝ)^(7/10:ℝ) ≤ Graph.sums F.base u₀ (labels hn hc) B.t₁ l :=
  le_trans (le_of_lt e) (physical h l)

lemma unique (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (Q : (⊤ : SimpleGraph (Fin n)).Subgraph)
    (u : Q.Connected) (v : Q.coe.IsAcyclic) (k : Q.edgeSet.ncard ≤ 302)
    (l : ∀ j ∈ Q.edgeSet,
      (n:ℝ)^(-2*Monitor.α₀) ≤ Graph.sums F.base u₀ (labels hn hc) B.t₁ j)
    (p : e₁ ∈ Q.edgeSet) (t : e₂ ∈ Q.edgeSet)
    (a : Hard F u₀ hn hc e₁) (b : Hard F u₀ hn hc e₂) :
    e₁ = e₂ := by
  have nd : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have r := (h.endpoint delta term).2.1.tree Q u v
    (k.trans (le_trans (by decide : 302 ≤ 302 * m0) (Stop.Tree_N r₁)))
  apply one_hard nd _ r _ _ _ (lower h a) (lower h b)
  · rwa [←Set.ncard_eq_toFinset_card]
  · intro j z; rw [Set.Finite.mem_toFinset] at z; exact l j z
  · rwa [Set.Finite.mem_toFinset]
  rwa [Set.Finite.mem_toFinset]

end
end CoulombR12.Incidence
