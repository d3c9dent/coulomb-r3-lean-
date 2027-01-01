import CoulombR12.Classical.Window
import CoulombR3.Section2.TowerUnique
/-! Uniqueness among all compactly supported classical solutions.
The competing solution need not have a Lipschitz gradient. -/
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
open CoulombR3.Section2.Background.Picard
namespace CoulombR12.C11
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
open Box
variable {R L T s d : ℝ} {f : ℝ → PhasePoint → ℝ}
variable (P : Density T)
theorem compare_first (Q : Tower.First T) (h0 : P.f 0 = Q.f 0) :
    ∀ t ∈ Icc 0 T, P.f t = Q.f t := by
  let R := 4 * max 1 (max P.c₀ Q.c₀)
  let L := 2 * max 1 (max P.cf Q.cf)
  have r : 4 ≤ R := by unfold R; linarith [le_max_left (1:ℝ) (max P.c₀ Q.c₀)]
  have l : 1 ≤ L := by unfold L; linarith [le_max_left (1:ℝ) (max P.cf Q.cf)]
  have rp : P.c₀ ≤ R/4 := by unfold R; linarith [le_max_right (1:ℝ) (max P.c₀ Q.c₀),le_max_left P.c₀ Q.c₀]
  have rq : Q.c₀ ≤ R := by unfold R; linarith [le_max_right (1:ℝ) (max P.c₀ Q.c₀),le_max_right P.c₀ Q.c₀,Q.hc₀]
  have lp : P.cf ≤ L/2 := by unfold L; linarith [le_max_right (1:ℝ) (max P.cf Q.cf),le_max_left P.cf Q.cf]
  have lq : Q.cf ≤ L := by unfold L; linarith [le_max_right (1:ℝ) (max P.cf Q.cf),le_max_right P.cf Q.cf,Q.hcf]
  let δ := (1/2)/K R L
  have hp := kp R L
  have hδ : 0 < δ := by unfold δ; positivity
  have step (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n*δ → P.f t = Q.f t := by
    induction n with
    | zero =>
      intro t ht h
      rw [show t = 0 by simpa using le_antisymm (by simpa using h : t ≤ 0) ht.1]
      exact h0
    | succ n ih =>
      intro t ht h
      rw [Nat.cast_succ] at h
      by_cases he : t ≤ n*δ
      · exact ih _ ht he
      let s := (n:ℝ)*δ
      have hs : s ∈ Icc 0 T := ⟨by unfold s; positivity,(le_of_not_ge he).trans ht.2⟩
      have eq := ih s hs le_rfl
      have a : Seed (P.f s) R L := by
        refine ⟨r,l,P.jet.slice hs,fun z => (P.jet.bd s hs z).trans (by linarith),
          fun z hz => (P.jet.supp s hs z hz).trans rp,?_⟩
        intro z w
        exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ => (P.phaseDeriv s hs y).hasFDerivWithinAt)
          (fun y _ => (P.derivBound s hs y).trans lp) convex_univ (mem_univ w) (mem_univ z)
      have st : s+(t-s) ≤ T := by linarith [ht.2]
      have b := Q.shifted hs.1 st rq lq
      rw [← eq] at b
      have hk : K R L*(t-s) ≤ 1/2 := by
        rw [mul_comm,← le_div_iff₀ hp]
        change t-s ≤ δ
        unfold s
        linarith
      have hh := Mild.unique a hk (shifted P hs.1 st (by linarith) (by linarith)) b
        (t-s) ⟨sub_nonneg.mpr (le_of_not_ge he),le_rfl⟩
      simpa [shift,Tower.First.shift] using hh
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  exact step n t ht ((div_lt_iff₀ hδ).mp hn).le
end
end CoulombR12.C11
