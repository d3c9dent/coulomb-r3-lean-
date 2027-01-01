import CoulombR12.MarkPins.Echo

/-! Quantitative perturbation, the slow cutoff and the fast velocity exclusion. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Returns Passages
open Initial (lag lag_pos ud Parent probe)
variable {n k : ℕ} {a T P Q p r R s t u d ψ L D C : ℝ} {F : FlowData a T}
    {J K K' E : Set PhasePoint} {x y z w : PhasePoint}
attribute [local irreducible] Density.move
open Marks (wide mark speed gap cutoff)
variable {N : ℝ} {e : PhasePoint}

lemma approx (hu : u ∈ Icc 0 T) {a b : PhasePoint} {X Y Z : ℝ}
    (parent : ‖b - F.toDensity.move 0 u z‖ ≤ Y)
    (son : ‖a - F.toDensity.move 0 u x‖ ≤ X)
    (pin : ‖e - (a-b)‖ ≤ Z)
    (budget : growth F.toDensity * (X+Y+Z) ≤ P) :
    dist (child F u z e) x ≤ P := by
  have m : dist (F.toDensity.move 0 u z + e) (F.toDensity.move 0 u x) ≤ X+Y+Z := by
    rw [dist_eq_norm,show F.toDensity.move 0 u z + e - F.toDensity.move 0 u x =
      (a-F.toDensity.move 0 u x + (F.toDensity.move 0 u z - b)) + (e-(a-b)) by abel]
    rw [norm_sub_rev] at parent
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add son parent)) pin)
  have j := (F.toDensity.move_lipschitz hu F.origin).dist_le_mul
    (F.toDensity.move 0 u z + e) (F.toDensity.move 0 u x)
  rw [F.toDensity.inverse_move F.origin hu] at j
  exact j.trans ((mul_le_mul_of_nonneg_left m (growth_pos F.toDensity).le).trans budget)

theorem slow (n₁ : 1 ≤ N) (qp : 0 < Q) (l : Q ≤ cutoff N ψ) :
    Q ≤ wide N (15*ψ) Q := by
  have np := zero_lt_one.trans_le n₁
  apply le_of_sq_le_sq _ (Marks.wide_pos np qp).le
  rw [Initial.wide_sq np qp,le_div_iff₀ qp,← pow_succ]
  apply (pow_le_pow_left₀ qp.le l _).trans
  rw [cutoff,←Real.rpow_mul_natCast np.le]
  apply Real.rpow_le_rpow_of_exponent_le n₁
  push_cast
  linarith

def cutoffV (F : FlowData a T) (Q : ℝ) := Q / (16*growth F.toDensity)

lemma cutoffV_pos (F : FlowData a T) (qp : 0 < Q) : 0 < cutoffV F Q :=
  div_pos qp (by positivity [growth_pos F.toDensity])

theorem to_block (h : Echo F J N ψ Q P u z e) (np : 0 < N) (qp : 0 < Q)
    (l : wide N ψ Q ≤ P) (b : ‖e‖ ≤ R) (sm : Q ≤ cutoff N ψ → R ≤ P) :
    e ∈ block F J P R u z := by
  refine ⟨b,(h.alternative np qp l).imp_left fun i => (sm i).trans ?_⟩
  exact le_mul_of_one_le_left ((Marks.wide_pos np qp).le.trans l)
    (by linarith [growth_pos F.toDensity])

theorem to_separate (h : Echo F J N ψ Q P u z e) (np : 0 < N) (qp : 0 < Q)
    (l : wide N ψ Q ≤ P) (b : ‖e.1‖ ≤ P) (big : cutoff N ψ < Q)
    (a : P ≤ cutoffV F Q) :
    signal F J P (child F u z e) z ∧ cutoffV F Q < ‖e.2‖ := by
  refine ⟨(h.alternative np qp l).resolve_left big.not_ge,
    h.velocity big (cutoffV_pos F qp) a ?_ b⟩
  exact le_of_eq (mul_div_cancel₀ Q (by positivity [growth_pos F.toDensity]))

end
end CoulombR12.MarkPins
