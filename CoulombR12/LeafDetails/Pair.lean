import CoulombR12.PolyDetails.Partition

/-! The two inverse cubes suffice. Summing a row costs at most twice the unordered scale and introduces no dependence on the size of the group. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.LeafDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}

theorem cubic {N x y : ℝ} (p : 0 < N) (u : 0 < x) (v : 0 < y) :
    secantKernel 2 N x y ≤ 2*((N*x^3)⁻¹ + (N*y^3)⁻¹) := by
  unfold secantKernel
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (x-y)) (add_nonneg u.le v.le)]

def cube (P : GroupSystem k) (t : ℝ) (i j : Fin k) :=
  (P.N*P.r i j t ^ 3)⁻¹

theorem row (sub : Icc c d ⊆ P.J) (ht : t ∈ Icc c d) (i : Fin k) :
    (∑ j ∈ P.partners i, cube P t i j) + P.L₀ ≤ 2*scaleB P c d := by
  have h : ∑ j ∈ P.partners i, cube P t i j ≤ pairDensity P t := by
    refine Finset.single_le_sum (f:=fun i => ∑ j ∈ P.partners i, cube P t i j)
      (fun p _ => ?_) (Finset.mem_univ i)
    exact Finset.sum_nonneg fun _ _ =>
      inv_nonneg.mpr (mul_nonneg P.hN.le (pow_nonneg (norm_nonneg _) _))
  linarith [le_intervalB P sub ht, (scale_eq sub (ht.1.trans ht.2)).1,P.hL₀]

theorem pair (hk : 0 < k) (hn : X.N = Y.N) (g : X.cls = Y.cls)
    (ap : 0 < a) (sub : Icc c d ⊆ X.J) (sub' : Icc c d ⊆ Y.J)
    (ht : t ∈ Icc c d) {j : Fin k} (sim : X.sim i j) :
    ‖X.N⁻¹ • (coulombK (X.x i t-X.x j t) - coulombK (Y.x i t-Y.x j t))‖ ≤
      4*a*leafW hk X Y a t * (cube X.toGroupSystem t i j + cube Y.toGroupSystem t i j) := by
  have s' : Y.sim i j := ⟨by rw [←g]; exact sim.1,sim.2⟩
  have p := X.hsep i j sim.1 sim.2 t (sub ht)
  have q := Y.hsep i j s'.1 s'.2 t (sub' ht)
  have h := norm_coulombK_sub_le X.hN (norm_pos_iff.mp p) (norm_pos_iff.mp q)
  have r : ‖(X.x i t-X.x j t) - (Y.x i t-Y.x j t)‖ ≤ 2*a*leafW hk X Y a t := by
    rw [show (X.x i t-X.x j t) - (Y.x i t-Y.x j t) =
      (X.x i t-Y.x i t) - (X.x j t-Y.x j t) by abel]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_x_sub_le_leafW hk X Y ap t i,norm_x_sub_le_leafW hk X Y ap t j]
  have pn := X.hN
  refine (h.trans (mul_le_mul (cubic pn p q) r (norm_nonneg _) (by positivity))).trans ?_
  unfold cube GroupSystem.r
  rw [←hn]
  exact le_of_eq (by ring)

end
end CoulombR12.LeafDetails
