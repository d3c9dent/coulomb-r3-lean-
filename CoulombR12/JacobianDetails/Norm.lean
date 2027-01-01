import CoulombR12.JacobianDetails.Components

/-! Expansion of the applied force into scalar input columns. The response is controlled by the one-norm of the force. -/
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

def entry (ha : 0 ≤ a) (g : Force a V) (z : ℝ → State n)
    (t : ℝ) (i : V) (d : Fin 3) : ℝ :=
  inner ℝ (basis d) (curve ha (g i) t (z t))

def total (ha : 0 ≤ a) (g : Force a V) (z : ℝ → State n) (t : ℝ) : ℝ :=
  ∑ i, ∑ d, |entry ha g z t i d|

theorem total_int (ha : 0 ≤ a) (g : Force a V) {z : ℝ → State n}
    (hz : IntegrableOn z (Icc 0 a)) : IntegrableOn (total ha g z) (Icc 0 a) := by
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun d _ =>
    ((innerSL ℝ (basis d)).integrable_comp (on_apply (cont_curve ha (g i)).continuousOn hz)).abs

theorem force_split (ha : 0 ≤ a) (g : Force a V) (z : ℝ → State n) (t : ℝ) :
    curve ha (boost g) t (z t) =
      ∑ i, ∑ d, entry ha g z t i d • fire i (basis d) := by
  rw [boost_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (fire i) (basis.sum_repr' (curve ha (g i) t (z t)))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

theorem impulse (h : Bounds L ha A X) {v t : ℝ} (hv : L.off a v) (ht : t ∈ Icc 0 a)
    (g : Force a V) (z : ℝ → State n) (j : V) (b : Bool) (d : Fin 3) (hr : |r| ≤ 1) :
    |channel j b d (L.green ha A t v (r • curve ha (boost g) v (z v)))| ≤ X*total ha g z v := by
  rw [map_smul,map_smul,smul_eq_mul,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hr).trans
  rw [force_split ha g z v,total,Finset.mul_sum]
  simp only [map_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_smul,map_smul,smul_eq_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h.2 v hv i k t ht j b d) (abs_nonneg _)

end
end CoulombR12.JacobianDetails
