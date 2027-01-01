import CoulombR12.Dependence.Path

/-! A priori bounds for the competing force, gradient and characteristic vector field. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

/-- Uniform control of the field and of its full spatial derivative at one time. -/
structure Close (P : Density T) (Q : Density S) (t e : ℝ) : Prop where
  value : ∀ x, ‖field P Q t x‖ ≤ e
  deriv : ∀ x, ‖Q.J t x - P.J t x‖ ≤ e

lemma Close.lip (h : Close P Q t ε) (i : t ∈ Icc 0 S) (j : t ∈ Icc 0 T) (x y : R3) :
    ‖field P Q t x - field P Q t y‖ ≤ ε * ‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => ((Q.de t i z).sub (P.de t j z)).hasFDerivWithinAt) (fun z _ => h.deriv z)
    convex_univ (mem_univ y) (mem_univ x)

def ceiling (P : Density T) := P.M+1
lemma one (P : Density T) : 1 ≤ ceiling P := le_add_of_nonneg_left P.m_nonneg
lemma pos (P : Density T) : 0 < ceiling P := zero_lt_one.trans_le (one _)

lemma Close.force (h : Close P Q t ε) (j : t ∈ Icc 0 T) (u : ε ≤ 1) (x : R3) :
    ‖selfField Q.f t x‖ ≤ ceiling P :=
  (norm_le_norm_sub_add _ (selfField P.f t x)).trans
    ((add_le_add ((h.value x).trans u) (P.be _ j x)).trans_eq (add_comm _ _))

lemma Close.gradient (h : Close P Q t ε) (j : t ∈ Icc 0 T) (u : ε ≤ 1) (x : R3) :
    ‖Q.J t x‖ ≤ ceiling P :=
  (norm_le_norm_sub_add _ (P.J t x)).trans
    ((add_le_add ((h.deriv x).trans u) (P.bj _ j x)).trans_eq (add_comm _ _))

lemma Close.vector (h : Close P Q t ε) (i : t ∈ Icc 0 S) (j : t ∈ Icc 0 T) (u : ε ≤ 1)
    (z w : PhasePoint) :
    ‖(z.2,selfField Q.f t z.1) - (w.2,selfField Q.f t w.1)‖ ≤ ceiling P * ‖z-w‖ := by
  have g : ‖selfField Q.f t z.1 - selfField Q.f t w.1‖ ≤ ceiling P * ‖z.1-w.1‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (Q.de t i x).hasFDerivWithinAt) (fun x _ => h.gradient j u x)
      convex_univ (mem_univ w.1) (mem_univ z.1)
  rw [Prod.norm_def]
  exact max_le ((norm_snd_le (z-w)).trans (le_mul_of_one_le_left (norm_nonneg _) (one P)))
    (g.trans (mul_le_mul_of_nonneg_left (norm_fst_le (z-w)) (pos P).le))

end
end CoulombR12.Dependence
