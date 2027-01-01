import CoulombR12.ClassDetails.Shells

/-! Every occupied shell of a nonisolated edge has a heavy adjacent edge. Both upper bounds hold on the entire family of shells. -/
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
variable {V : VlasovBackground} {ε : ℝ} {p : LocalTestParams} {e : LocalEdge P}

def Control (V : VlasovBackground) (p : LocalTestParams) (e : LocalEdge P)
    (T Tbar A ε : ℝ) :=
  ∀ m : ℕ, (e.scaleWindow m).Nonempty →
    (∀ f : LocalEdge P, e.Adj f →
      (f.omega T Tbar A).real univ ≤ P.N^(1-p.rho) * LocalEdge.dyadicScale m ^ 2) →
    signal V e P.t₁ ≤ ε * (LocalEdge.dyadicScale m / 2)

lemma witness (h0 : P.t₀ = 0) (ep : 0 ≤ ε) (control : Control V p e T Tbar A ε)
    (failure : ¬ AtScale V e ε) (m : ℕ) (hm : (e.scaleWindow m).Nonempty) :
    ∃ f : LocalEdge P, e.Adj f ∧
      P.N^(1-p.rho) * LocalEdge.dyadicScale m ^ 2 < (f.omega T Tbar A).real univ := by
  by_contra! no
  have b := control m hm no
  obtain ⟨t,ht⟩ := hm
  have hs : 0 ≤ P.t₁ := h0 ▸ P.ht
  have q : LocalEdge.dyadicScale m / 2 < P.qScale e.left e.right (min P.t₁ (max t 0)) := ht.1
  exact failure ⟨_,⟨le_min hs (le_max_right ..),min_le_left ..⟩,
    b.trans (mul_le_mul_of_nonneg_left q.le ep)⟩

theorem per_shell (h0 : P.t₀ = 0) (ep : 0 ≤ ε) (control : Control V p e T Tbar A ε)
    (failure : ¬ AtScale V e ε) (safe : NoStrictFirstThree P p T Tbar A) (m : ℕ) :
    (e.omega T Tbar A).real (e.scaleWindow m) ≤ P.N^p.lam ∧
    (LocalEdge.dyadicScale m ≤ P.N^(-p.sigma) →
      (e.dStar Tbar).real (e.scaleWindow m) ≤ P.N^(-p.a)) := by
  by_cases hm : (e.scaleWindow m).Nonempty
  · obtain ⟨f,hf,g⟩ := witness h0 ep control failure m hm
    exact ⟨le_of_not_gt fun h => (not_lt_of_ge (safe.weight e f hf m h)) g,
      fun small => le_of_not_gt fun h => (not_lt_of_ge (safe.slow e f hf m small h)) g⟩
  rw [not_nonempty_iff_eq_empty.mp hm,measureReal_empty,measureReal_empty]
  exact ⟨Real.rpow_nonneg P.hN.le _,fun _ => Real.rpow_nonneg P.hN.le _⟩

end
end CoulombR12.ClassDetails
