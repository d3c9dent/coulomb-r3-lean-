import CoulombR12.SpreadIntegral.Chord
import CoulombR12.OmissionDetails.Scale

/-! Cancel the span in the density estimate, preserving the exact two terms, then dominate each separately by the final scale. No upper bound on the dyadic exponent is needed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpreadIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open TreeVolume (Config)
open Spread (Layout)
open CycleVisit
set_option linter.unusedSectionVars false
attribute [local irreducible] Returns.Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d J E s t p q u v w H G A M τ : ℝ}
  {F : FlowData a T} {K : Set PhasePoint} {h : Layout D I} {i j : V} {Y : Config I}
  {l : 2 ≤ D.dist i j} {ρ : ℝ → ℝ≥0∞}

def tolerance (N M τ : ℝ) := min 1 (OmissionDetails.radius N M τ)
def direct (N M τ A : ℝ) :=
  N^(-1+2*A)*(1+N^(1/3:ℝ)*tolerance N M τ)
def held (N M τ d : ℝ) := d*tolerance N M τ^2

lemma tolerance_pos (np : 0 < N) (M τ : ℝ) : 0 < tolerance N M τ := by
  unfold tolerance OmissionDetails.radius;positivity

lemma velocity (np : 0 < N) (floor : N^(-(1/3:ℝ)) ≤ q) (rn : 0 ≤ R) :
    (q+R)/q ≤ 1+N^(1/3:ℝ)*R := by
  rw [Real.rpow_neg np.le] at floor
  have qp := (by positivity : 0 < (N^(1/3:ℝ))⁻¹).trans_le floor
  rw [add_div,div_self qp.ne',div_eq_inv_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((inv_anti₀ (by positivity) floor).trans_eq (inv_inv _)) rn)

theorem pieces (np : 0 < N) (dp : 0 < d) (gn : 0 ≤ G) (hp : 0 ≤ H) (jp : 1 ≤ J)
    (floor : N^(-(1/3:ℝ)) ≤ q) (cap : q+tolerance N M τ ≤ Q) (A : ℝ) :
    amount N G J H A d q (tolerance N M τ)*(d/2)⁻¹ ≤
      2*factor J*(6*G*H*direct N M τ A+Q^2*held N M τ d) := by
  have rn := tolerance_pos np M τ
  have qp := (Real.rpow_pos_of_pos np _).trans_le floor
  have fp₀ := fp jp
  unfold direct held amount
  calc
    _ = 2*factor J*(6*G*H*(N^(-1+2*A)*((q+tolerance N M τ)/q))+
        (q+tolerance N M τ)^2*(d*tolerance N M τ^2)) := by field_simp
    _ ≤ _ := by have e := velocity np floor rn.le;gcongr

theorem power (nn : 1 ≤ N) (mn : 0 ≤ M) (an : 0 ≤ A) (tn : 0 ≤ τ) (hi : d ≤ 2) :
    direct N M τ A ≤ 2*N^(-1+M+2*A+2*τ) ∧
    held N M τ d ≤ 2*N^(-1+M+2*A+2*τ) := by
  have np := zero_lt_one.trans_le nn
  have b : tolerance N M τ ≤ OmissionDetails.radius N M τ := min_le_right ..
  have v : N^(1/3:ℝ)*tolerance N M τ ≤ N^(M+2*τ) := by
    refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ N^(1/3:ℝ))).trans ?_
    rw [OmissionDetails.exponent np,← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)
  constructor
  · have j := add_le_add (Real.one_le_rpow nn (show 0 ≤ M+2*τ by positivity)) v
    rw [←two_mul] at j
    refine (mul_le_mul_of_nonneg_left j (Real.rpow_nonneg np.le (-1+2*A))).trans_eq ?_
    rw [mul_left_comm,←Real.rpow_add np]
    congr 2
    ring
  have dn := (tolerance_pos np M τ).le
  refine (mul_le_mul hi (pow_le_pow_left₀ dn b 2) (sq_nonneg _) (by norm_num)).trans ?_
  rw [OmissionDetails.squared np]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nn (by linarith))
    (by norm_num)

end
end CoulombR12.SpreadIntegral
