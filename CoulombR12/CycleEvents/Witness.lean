import CoulombR12.CommonStop.Theorem

/-! Unmarked cycle events at the common stopping time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleEvents
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Passages.Angles
open Returns (Weights)
open Initial (background)
open CommonStop (Study)
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open CoulombR3.Section3.Stop (Decay)
variable {n : ℕ} {a σ e : ℝ} {F : FlowData a σ} {W : Weights}
    {X : Set (State n)} (s : Study F W e)
set_option maxRecDepth 4096

abbrev Block (n : ℕ) := (⊤ : SimpleGraph (Fin n)).Subgraph

/-- A witnessing cycle with its two possible initial seeds. We allow
any connected enlargement of that seed, including every result of the
enlargement procedure, and test the absence of marks on the whole block. -/
def Witness (o : s.Obs X) (x : X) (A : Block n) : Prop :=
  let l := labels o.hn (o.hc x)
  let t := (o.paths x).t₁
  let w := Graph.sums (background F) s.A l t
  let q := Monitor.quant F s.A l t
  A.Connected ∧ (∀ h ∈ A.edgeSet, ¬Marks.marked (background F) s.A.ψ (l h)) ∧
  ∃ i ∈ Finset.range (s.w.g+1), ∃ j ∈ Finset.range s.w.J,
    ∃ C : Finset (Sym2 (Fin n)), loopSet ⊤ C ∧ (↑C : Set _) ⊆ A.edgeSet ∧
    ∃ h : C.Nonempty, (n:ℝ)^(-(2*Scales.lo s.w i j)) ≤
      cycleSpan q C h * cycleMinWeight w C h ∧
      ((C.card ≤ Sync.size s.w.g (Scales.hi s.w i j) ∧
        ∀ f ∈ C, (n:ℝ)^(Scales.hi s.w i j) ≤ w f) ∨
       ∃ I : Block n, I ≤ A ∧ I.Connected ∧ I.edgeSet.ncard ≤ Sync.size s.w.g (Scales.hi s.w i j) ∧
        2 ≤ graphNullity I.coe ∧ (↑C : Set _) ⊆ I.edgeSet ∧
        ∀ f ∈ I.edgeSet, (n:ℝ)^(-Scales.lo s.w i j) ≤ w f)

theorem cycle_of_witness {o : s.Obs X} {x : X} {A : Block n} (h : Witness s o x A) :
    o.cycle x := by
  obtain ⟨_,_,i,hi,j,hj,C,l,_,m,p,b⟩ := h
  refine ⟨i,hi,j,hj,C,l,m,p,?_⟩
  rcases b with h | ⟨I,_,c,k,r,u,h⟩
  · exact Or.inl h
  exact Or.inr ⟨I,c,k,r,u,h⟩

/-- Physical mass in w_h, as distinct from the possibly raised graph
weight in the cycle alarm. -/
def physical (o : s.Obs X) (x : X) (h : Sym2 (Fin n)) :=
  Graph.realMass (background F) s.A (labels o.hn (o.hc x) h) (o.paths x).t₁

def largePair (o : s.Obs X) (x : X) (A : Block n) : Prop :=
  ∃ h ∈ A.edgeSet, ∃ g ∈ A.edgeSet, h ≠ g ∧
    (n:ℝ)^μ₁ ≤ physical s o x h ∧ (n:ℝ)^μ₁ ≤ physical s o x g

def largeAngle (o : s.Obs X) (x : X) (A : Block n) : Prop :=
  ∃ h ∈ A.edgeSet, (n:ℝ)^μ₀ ≤ physical s o x h ∧
    (n:ℝ)^(-2*ι₀) ≤ angle (labels o.hn (o.hc x) h)

end
end CoulombR12.CycleEvents
