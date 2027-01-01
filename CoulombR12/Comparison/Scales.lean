import CoulombR12.Route.Incident
import CoulombR12.Monitor.Bounds
import CoulombR12.Exceptional.PhysicalTargets

/-! Internal radii for using the coarse launch test at exactly the R12 scale. The translation and the comparison error both fit in the original test. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

def error (N : ℝ) := N^(-(0.1:ℝ))
def drift (N : ℝ) := N^(-(0.03:ℝ))
def radius (N : ℝ) := N^(-(0.0012:ℝ))

structure Sizes (P : Density T) (a C N : ℝ) : Prop where
  one : 1 ≤ N
  space : error N + Jump.width C N ≤ drift N
  free : N^Jump.freeExp + drift N ≤ radius N
  small : growth P*drift N + radius N ≤ N^(-(0.001:ℝ))
  pair : 2*error N ≤ N^Jump.snapExp
  shear : (1+a)*C*error N ≤ (roughDelta N)^2
  target : N^(-(0.499:ℝ)) ≤ radius N

theorem scales (P : Density T) (an : 0 ≤ a) (cn : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, Sizes P a C N := by
  have p := growth_pos P
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Route.constants (1+C) (by positivity) (by norm_num : -(1/20:ℝ) < -(0.03:ℝ)),
    Route.constants 2 (by norm_num) (by norm_num [Jump.freeExp] : Jump.freeExp < -(0.0012:ℝ)),
    Route.constants (growth P+1) (by positivity) (by norm_num : -(0.0012:ℝ) < -(0.001:ℝ)),
    Route.constants 2 (by norm_num) (by norm_num [Jump.snapExp] : -(0.1:ℝ) < Jump.snapExp),
    Route.constants ((1+a)*C) (by positivity)
      (by norm_num [Jump.exponent] : -(0.1:ℝ) < Jump.exponent * ↑(2:ℕ))]
      with N n x y z h j
  have np := zero_lt_one.trans_le n
  have pow {s t : ℝ} (a : s ≤ t) := Real.rpow_le_rpow_of_exponent_le n a
  rw [Real.rpow_mul_natCast np.le] at j
  refine ⟨n,?_,?_,?_,h,j,pow (by norm_num)⟩
  · rw [Jump.width,Tree.radius_eq np]
    rw [add_mul,one_mul] at x
    exact (add_le_add (pow (by norm_num : -(0.1:ℝ) ≤ -(1/20:ℝ))) le_rfl).trans x
  · rw [two_mul] at y
    exact (add_le_add le_rfl (pow (by norm_num [Jump.freeExp] : -(0.03:ℝ) ≤ Jump.freeExp))).trans y
  rw [add_mul,one_mul] at z
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (pow (by norm_num : -(0.03:ℝ) ≤ -(0.0012:ℝ))) p.le) le_rfl).trans z

end
end CoulombR12.Comparison
