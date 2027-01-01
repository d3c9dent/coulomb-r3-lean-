import CoulombR12.Critical.Normalized

/-! The first possible negative test has a positive onset with nonnegative form there. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Critical
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Directional
variable {U : ℝ} {Q : Density U} {u : ℝ → R3}
attribute [local irreducible] Density.J m

def bad (P : Density T) := {s | 0 < s ∧ s ≤ T ∧ Negative P s}
def onset (P : Density T) := sInf (bad P)

lemma bound_below (P : Density T) (h : S ∈ bad P) : (P.M+1)⁻¹ ≤ S := by
  have n := P.m_nonneg
  have p := h.1
  by_contra! a
  rw [← one_div] at a
  have b : S*(P.M+1) < 1 := (lt_div_iff₀ (by positivity)).mp a
  have u : S ≤ 1 := by nlinarith [mul_nonneg p.le n]
  have l : P.M*S^2 ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left b.le p.le,u,sq_nonneg S]
  obtain ⟨v,i,k⟩ := h.2.2
  exact k.not_ge (Directional.short_interval P p.le h.2.1 l v i)

lemma earlier (h : S ∈ bad P) : ∃ s ∈ bad P, s < S := by
  obtain ⟨v,i,k⟩ := (sign P h.1 h.2.1).mp h.2.2
  obtain ⟨δ,p,j⟩ := Metric.continuousOn_iff.mp (continuous P i) S ⟨h.1.le,h.2.1⟩ _
    (neg_pos.mpr k)
  let s := max (S/2) (S-δ/2)
  have a : 0 < s := (half_pos h.1).trans_le (le_max_left ..)
  have b : s < S := max_lt (half_lt_self h.1) (by linarith)
  have c := b.le.trans h.2.1
  refine ⟨s,⟨a,c,(sign P a c).mpr ⟨v,i,?_⟩⟩,b⟩
  have g : dist s S < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr b)]
    linarith [show S-δ/2 ≤ s from le_max_right ..]
  have m := j s ⟨a.le,c⟩ g
  rw [Real.dist_eq] at m
  linarith [(abs_lt.mp m).2]

theorem threshold (P : Density T) (ht : 0 < T) (h : Negative P T) :
    0 < onset P ∧ onset P < T ∧ Nonnegative P (onset P) ∧
      ∀ s : ℝ, onset P < s → ∃ b ∈ bad P, b < s := by
  have n : (bad P).Nonempty := ⟨T,ht,le_rfl,h⟩
  have j : BddBelow (bad P) := ⟨_,fun _ => bound_below P⟩
  have m : 0 < onset P := lt_of_lt_of_le
    (inv_pos.mpr (add_pos_of_nonneg_of_pos P.m_nonneg one_pos))
    (le_csInf n (fun _ => bound_below P))
  obtain ⟨t,u,l⟩ := earlier (show T ∈ bad P from ⟨ht,le_rfl,h⟩)
  have g : onset P < T := (csInf_le j u).trans_lt l
  refine ⟨m,g,?_,fun _ e => exists_lt_of_csInf_lt n e⟩
  intro v i
  by_contra! k
  obtain ⟨s,w,e⟩ := earlier (show onset P ∈ bad P from ⟨m,g.le,v,i,k⟩)
  exact e.not_ge (csInf_le j w)

end
end CoulombR12.Critical
