import CoulombR12.Fan.Graph

/-! Lemma l:pack on every injectively labelled present graph in a common physical sample. -/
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
theorem Few.pack {V : Type} [Fintype V] [DecidableEq V] {M0 : ℕ}
    (q : Few F u₀ y₀ P M0)
    (D : SimpleGraph V) (hD : D.IsTree) (root : V)
    (G : SimpleGraph V) (hn : 1 ≤ m)
    (f : G →g graph F u₀ P y₀) (inj : Injective f)
    (chords : Finset (Sym2 V))
    (hchords : ∀ e ∈ chords, IsPresentChord D hD G e)
    (hK : packK m M0 ≤ chords.card) :
    (∃ F : Finset (Sym2 V), F ⊆ chords ∧ F.card = m ∧
      (∀ e ∈ F, chordCycleLen D e ≤ 300) ∧
      (F : Set (Sym2 V)).Pairwise fun e₁ e₂ =>
        Disjoint (chordCycleVerts D hD e₁) (chordCycleVerts D hD e₂)) ∨
    (∃ (I : Finset V) (w : V → V),
      2 * m ≤ I.card ∧
      (∀ z ∈ I, s(z, w z) ∈ chords) ∧
      ((I : Set V).Pairwise fun z₁ z₂ => 64 < D.dist z₁ z₂) ∧
      (∀ z ∈ I, 32 < D.dist z root) ∧
      (∀ z ∈ I, ∀ z' ∈ I, 32 < D.dist (w z) z') ∧
      (let S := insert root (I ∪ I.image w)
       let U := spanTree D hD root S
       letI := Classical.decRel U.Adj
       ∃ I' ⊆ I, m ≤ I'.card ∧ ∀ z ∈ I',
         ∃ hz : z ∈ spanVerts D hD root S,
         ∃ b ∈ packBands,
           1 ≤ (treeLevel U ⟨z, hz⟩ b).card ∧
           (treeLevel U ⟨z, hz⟩ b).card ≤ 5 ∧
           (∀ v, b ≤ U.dist ⟨z, hz⟩ v → U.dist ⟨z, hz⟩ v ≤ b + 4 → U.degree v = 2) ∧
           (∀ v, U.dist ⟨z, hz⟩ v = b →
             ∃ u, U.dist ⟨z, hz⟩ u = b + 4 ∧ ∃ p : U.Walk v u, p.length = 4))) :=
  lemma_2_5_pack D hD root G hn (q.restrict f inj) chords hchords hK

end
end CoulombR12.Fan
