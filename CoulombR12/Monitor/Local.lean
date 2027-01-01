import CoulombR12.Scales.Steps
import CoulombR12.Graph.Weights
import CoulombR3.Section3.StopContact
import CoulombR12.Convergence.Background

/-! The original five physical tests depend only on the interval,
the initial pulse extension, and the physical trajectory. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Stop (shells disjoint_shell)

def pairAt (T Tbar : ℝ) (p : LocalTestParams) (A : ℝ) (e f : LocalEdge P) (s : ℝ) :=
  (∃ j ∈ shells n,
    (P.N^p.lam ≤ Wt e T Tbar A (e.scaleWindow j) s ∨
     (LocalEdge.dyadicScale j ≤ P.N^(-p.sigma) ∧
       P.N^(-p.a) ≤ Dt e Tbar (e.scaleWindow j) s)) ∧
    P.N^(1-p.rho) * LocalEdge.dyadicScale j^2 ≤ Wt f T Tbar A univ s) ∨
  (P.N^(1-3*p.sigma) ≤ Wt f T Tbar A univ s ∧ P.N^(-p.a/2) ≤ Dt e Tbar univ s ∧
    P.N^(-(1/1000:ℝ)) ≤ Rt e T Tbar A s) ∨
  (P.N^(1-p.rhoStar) * e.initialScale^2 ≤ Wt e T Tbar A univ s ∧
    P.N^p.lamStar ≤ Wt f T Tbar A univ s)

def intervalAt (T Tbar : ℝ) (p : LocalTestParams) (A : ℝ) (e : LocalEdge P)
    (s a b : ℝ) :=
  P.N^(1-4*p.chi) * e.initialScale^2 ≤ Wt e T Tbar A (Icc a b) s ∧
  P.N^(-10*p.chi) ≤ ∑ f ∈ e.neighbors, Dt f Tbar (Icc a b ∩ Ioi 0) s

def intervalHit (T Tbar : ℝ) (p : LocalTestParams) (A : ℝ) (e : LocalEdge P) (s : ℝ) :=
  P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale ∧
  ∃ a b, -Tbar ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b-a ≤ P.N^(-p.nu) ∧ intervalAt T Tbar p A e s a b

def localAt (T Tbar : ℝ) (p : LocalTestParams) (A : ℝ) (P : GroupSystem n) (s : ℝ) :=
  (∃ e f : LocalEdge P, e.Adj f ∧ pairAt T Tbar p A e f s) ∨
  (∃ e : LocalEdge P, intervalHit T Tbar p A e s)

def localHit (r : Coordinates.Range) (T Tbar : ℝ) (A : ℝ) (P : GroupSystem n) (s : ℝ) :=
  ∃ i ∈ Finset.range (r.g+2), localAt T Tbar (Scales.params r i) A P s


structure Setup (P : GroupSystem n) : Prop extends Graph.Setup P where
  size : P.N = n
lemma shell_number (l : Setup P) {j : ℕ} (m : s ∈ e.scaleWindow j) : j ∈ shells n := by
  have v := e.scaleWindow_cover l.h0 (le_trans (by norm_num) l.n₃)
  rw [l.size] at v
  have z := v.symm ▸ (mem_univ s)
  obtain ⟨i,u,w⟩ := mem_iUnion₂.mp z
  rcases lt_trichotomy i j with a|rfl|b
  · exact False.elim (disjoint_shell a _ w m)
  · exact u
  exact False.elim (disjoint_shell b _ m w)

lemma shell_paid {μ : Measure ℝ} {j : ℕ} (l : Setup P) (v : 0 < PrefixMass.mass μ (e.scaleWindow j) s) :
    j ∈ shells n := by
  obtain ⟨x,_,m⟩ := nonempty_of_measure_ne_zero (μ:=μ)
    (s:=Iic s ∩ e.scaleWindow j) (fun h => by simp [PrefixMass.mass,Measure.real,h] at v)
  exact shell_number l m
lemma safe (l : Setup P) (h : ¬localAt T Tbar p A P s) :
    PrefixMass.Safe P p T Tbar A s := by
  have pos := Real.rpow_pos_of_pos P.hN
  constructor
  · intro e f v j m
    exact le_of_not_gt fun t => h (.inl ⟨e,f,v,.inl
      ⟨j,shell_paid (e:=e) l ((pos _).trans m),.inl m.le,t.le⟩⟩)
  · intro e f v j u m
    exact le_of_not_gt fun t => h (.inl ⟨e,f,v,.inl
      ⟨j,shell_paid (e:=e) l ((pos _).trans m),.inr ⟨u,m.le⟩,t.le⟩⟩)
  · intro e f v m z
    exact le_of_not_gt fun t => h (.inl ⟨e,f,v,.inr (.inl ⟨m.le,z.le,t.le⟩)⟩)
  · intro e f v m
    exact le_of_not_gt fun t => h (.inl ⟨e,f,v,.inr (.inr ⟨m.le,t.le⟩)⟩)
  · intro e a b m q v r z y
    exact le_of_not_gt fun t => h (.inr ⟨e,z,a,b,m,q,v,r,y.le,t.le⟩)


end
end CoulombR12.Monitor
