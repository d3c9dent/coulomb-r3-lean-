import CoulombR12.MarkDetails.Minimum

/-! The marked return tolerance relative to speed and the squares of the two separate errors. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MarkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

def budget (a b v τ : ℝ) := -1-a-b+max (3*v/2) (b+4*τ)
def hit (N Q C v : ℝ) := C*radius N Q*N^(3*v/4)
def outside (N b τ : ℝ) := N^(-(1/2:ℝ)+b/2+2*τ)

theorem ratio (np : 0 < N) (qp : 0 < Q) (cn : 0 ≤ C) (dn : 0 ≤ D)
    (hv : N^(2*v) ≤ D^2 * effective N Q) :
    hit N Q C v / Q ≤ C*D*N^(-v/4) := by
  have mp : 0 < effective N Q := by unfold effective;positivity
  have lo : N^v ≤ D*Real.sqrt (effective N Q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt mp.le,←Real.rpow_mul_natCast np.le]
    apply le_trans _ hv
    exact le_of_eq (by congr 1;push_cast;ring)
  unfold hit
  rw [radius_res np qp,div_le_iff₀ qp]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr mp)
  calc
    _ = C*Q*N^(-v/4)*N^v := by
      rw [mul_assoc (C*Q),←Real.rpow_add np,show -v/4+v=3*v/4 by ring]
      field_simp
    _ ≤ C*Q*N^(-v/4)*(D*Real.sqrt (effective N Q)) :=
      mul_le_mul_of_nonneg_left lo (by positivity)
    _ = _ := by ring

theorem scales (np : 0 < N) (qp : 0 < Q) :
    Q * hit N Q C v ^ 2 = C^2*N^(-1+3*v/2:ℝ) ∧
      outside N b τ ^ 2 = N^(-1+(b+4*τ):ℝ) := by
  constructor
  · unfold hit
    rw [mul_pow,mul_pow,radius_sq np qp,←Real.rpow_mul_natCast np.le,Real.rpow_add np,
      Real.rpow_neg np.le,Real.rpow_one,show 3*v/4*(↑(2:ℕ):ℝ) = 3*v/2 by push_cast;ring]
    field_simp
  unfold outside
  rw [←Real.rpow_mul_natCast np.le]
  congr 1
  push_cast
  ring

end
end CoulombR12.MarkDetails
