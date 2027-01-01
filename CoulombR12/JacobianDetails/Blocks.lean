import CoulombR12.JacobianDetails.Components

/-! Comparison with the vector response norm uniformly in the number of labels. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.JacobianDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V} {P η X Y r : ℝ}

lemma norm3 {z : R3} (hz : ∀ d, |inner ℝ (basis d) z| ≤ X) :
    ‖z‖ ≤ 3*X := by
  have eq := congrArg norm (basis.sum_repr' z)
  refine eq.ge.trans ((norm_sum_le ..).trans ?_)
  have h (d : Fin 3) (_ : d ∈ Finset.univ) : ‖inner ℝ (basis d) z • basis d‖ ≤ X := by
    rw [norm_smul,basis.orthonormal.1,Real.norm_eq_abs,mul_one]
    exact hz d
  exact (Finset.sum_le_sum h).trans_eq (by simp)

lemma to_block (h : Bounds L ha A X) : L.Bound ha A (9*X) := by
  have px := zero_le_one.trans h.1
  refine ⟨by positivity,?_⟩
  intro u hu i x hx t ht j
  let b : State n →L[ℝ] PhasePoint := ContinuousLinearMap.proj j.val
  let m := b.comp
    ((L.green ha A t u).comp (fire i))
  have step (k : Fin 3) : ‖m (basis k)‖ ≤ 3*X := by
    refine norm_prod_le_iff.mpr ⟨norm3 ?_,norm3 ?_⟩
    · exact h.2 u hu i k t ht j false
    exact h.2 u hu i k t ht j true
  have eq := congrArg m (basis.sum_repr' x)
  rw [map_sum] at eq
  change ‖m x‖ ≤ 9*X
  rw [←eq]
  refine (norm_sum_le ..).trans ?_
  have q (k : Fin 3) (_ : k ∈ Finset.univ) :
      ‖m (inner ℝ (basis k) x • basis k)‖ ≤ 3*X := by
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    have b := abs_real_inner_le_norm (basis k) x
    rw [basis.orthonormal.1,one_mul] at b
    exact (mul_le_of_le_one_left (norm_nonneg _) (b.trans hx)).trans (step k)
  exact (Finset.sum_le_sum q).trans_eq (by simp; ring)

end
end CoulombR12.JacobianDetails
