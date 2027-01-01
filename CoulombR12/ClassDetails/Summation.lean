import CoulombR12.ClassDetails.Nonisolated
import CoulombR12.Passages.Classification

/-! Strict large-N shell sums for physical weights on nonisolated edges. The sum for D⋆ is restricted to the entire slow subfamily. -/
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

open Passages LocalEdge Passages.Individual

def slow (P : GroupSystem k) (p : LocalTestParams) :=
  (levels P).filter (fun j => LocalEdge.dyadicScale j ≤ P.N^(-p.sigma))

lemma add_shells {S : Finset ℕ} (sub : S ⊆ levels P)
    {a b : ℝ} (count : ((⌈Real.logb 2 P.N⌉₊+1:ℕ):ℝ) < P.N^b)
    {w : ℕ → ℝ} (h : ∀ m ∈ S, w m ≤ P.N^a) :
    (∑ m ∈ S, w m) < P.N^(b+a) := by
  have g := Finset.card_le_card sub
  rw [levels,Finset.card_range] at g
  have u : (S.card:ℝ) < P.N^b := (Nat.cast_le.mpr g).trans_lt count
  refine (Finset.sum_le_sum h).trans_lt ?_
  rw [Finset.sum_const,nsmul_eq_mul,Real.rpow_add P.hN]
  exact mul_lt_mul_of_pos_right u (Real.rpow_pos_of_pos P.hN _)

theorem summation (p : LocalTestParams) :
    ∀ᶠ N : ℝ in atTop, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P)
      {T Tbar A ε : ℝ} {V : VlasovBackground}, P.N = N → P.t₀ = 0 → 0 < T → 0 ≤ ε →
      Control V p e T Tbar A ε → ¬ AtScale V e ε → NoStrictFirstThree P p T Tbar A →
      (e.omega T Tbar A).real univ =
        (∑ j ∈ levels P, (e.omega T Tbar A).real (e.scaleWindow j)) ∧
      (e.omega T Tbar A).real univ < P.N^(2*p.lam) ∧
      (∑ j ∈ slow P p, (e.dStar Tbar).real (e.scaleWindow j)) < P.N^(-p.a/2) := by
  filter_upwards [eventually_ge_atTop (3:ℝ),local_shellCount_eventually p.hlam_pos,
    local_shellCount_eventually (show 0 < p.a/2 from half_pos p.a_pos)]
      with N hn hw hd k P e T Tbar A ε V eq h0 tp ep control failure safe
  subst N
  have g := per_shell h0 ep control failure safe
  let : IsFiniteMeasure (e.omega T Tbar A) := ⟨(e.omega_finite h0 tp hn).lt_top⟩
  have q := shell_sum e h0 (by linarith) (e.omega T Tbar A)
  refine ⟨q,?_,?_⟩
  · rw [q,two_mul]
    exact add_shells (Finset.Subset.refl _) hw fun m _ => (g m).1
  · rw [show -p.a/2 = p.a/2 + -p.a by ring]
    exact add_shells (Finset.filter_subset _ _) hd fun m hm => (g m).2 (Finset.mem_filter.mp hm).2

end
end CoulombR12.ClassDetails
