import CoulombR12.ClassDetails.Adjacent
import CoulombR12.ClassDetails.Summation

/-! Select an actual fast occupied scale when D⋆ exceeds the slow-shell sum, then exhibit a large neighbour and use the spread test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClassDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

open LocalEdge Passages Passages.Individual
variable {V : VlasovBackground} {ε : ℝ} {p : LocalTestParams} {e : LocalEdge P}

lemma has_fast (h0 : P.t₀ = 0) (hn : 1 ≤ P.N)
    (d : P.N^(-p.a/2) < (e.dStar Tbar).real univ)
    (bound : (∑ j ∈ slow P p, (e.dStar Tbar).real (e.scaleWindow j)) ≤ P.N^(-p.a/2)) :
    ∃ j ∈ levels P, P.N^(-p.sigma) < LocalEdge.dyadicScale j ∧
      0 < (e.dStar Tbar).real (e.scaleWindow j) := by
  let : IsFiniteMeasure (e.dStar Tbar) := ⟨(e.dStar_finite h0).lt_top⟩
  by_contra! no
  have h : (∑ j ∈ slow P p, (e.dStar Tbar).real (e.scaleWindow j)) =
      ∑ j ∈ levels P, (e.dStar Tbar).real (e.scaleWindow j) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj g
    have f : P.N^(-p.sigma) < LocalEdge.dyadicScale j :=
      lt_of_not_ge (fun q => g (Finset.mem_filter.mpr ⟨hj,q⟩))
    exact le_antisymm (no j hj f) measureReal_nonneg
  rw [h,←shell_sum e h0 hn] at bound
  exact (not_le_of_gt d) bound

theorem recent (h0 : P.t₀ = 0) (hn : 1 < P.N) (ep : 0 ≤ ε)
    (control : Control V p e T Tbar A ε) (failure : ¬ AtScale V e ε)
    (safe : NoStrictFirstThree P p T Tbar A)
    (tree : ∀ f : LocalEdge P, e.Adj f →
      (e.omega T Tbar A).real univ * (f.omega T Tbar A).real univ ≤ P.N^(1+p.deltaStar))
    (d : P.N^(-p.a/2) < (e.dStar Tbar).real univ)
    (bound : (∑ j ∈ slow P p, (e.dStar Tbar).real (e.scaleWindow j)) ≤ P.N^(-p.a/2)) :
    ∃ j ∈ levels P, ∃ f : LocalEdge P, e.Adj f ∧ P.N^(-p.sigma) < LocalEdge.dyadicScale j ∧
      P.N^(1-3*p.sigma) < (f.omega T Tbar A).real univ ∧
      (e.omega T Tbar A).real univ < P.N^(4*p.sigma) ∧
      e.outsideMass T Tbar A ≤ P.N^(-(1/1000:ℝ)) := by
  obtain ⟨j,hj,hq,hj'⟩ := has_fast h0 hn.le d bound
  have g : (e.scaleWindow j).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hj'
    exact lt_irrefl _ hj'
  obtain ⟨f,hf,b⟩ := witness h0 ep control failure j g
  obtain ⟨l,u,v,r,s⟩ := fast p hn hq b ((mul_comm _ _).le.trans (tree f hf))
  have high := (l.trans u).trans b
  exact ⟨j,hj,f,hf,hq,high,(v.trans_lt r).trans_le s,safe.spread e f hf high d⟩

end
end CoulombR12.ClassDetails
