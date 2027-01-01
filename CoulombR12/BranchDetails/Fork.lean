import CoulombR12.BranchDetails.Quadratic

/-! Both parent paths and translations can coincide. The same constant controls the actual hit measure and the three-term expression in the text. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BranchDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Returns
open scoped Interval
set_option synthInstance.maxSize 8192

open Fork
variable {T D R : ℝ}

theorem fork (P : Density T) (tp : 0 < T) (dn : 0 ≤ D) (j : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃X Y⦄, Parent T D X → Parent T D Y → ∀ x y : R3, ∀ ρ : ℝ,
    0 < ρ → ρ ≤ 1 → ρ ≤ T →
    let r := ρ ^ (1/100:ℝ)
    let R₁ := ρ ^ (1/10:ℝ)
    ((law T R).prod (law T R)) (hit P X Y x y R ρ 0) ≤ ENNReal.ofReal (K * r^2) ∧
    K * r^2 ≤ K * (r^2 + R₁*(r^3)⁻¹ + ρ*r⁻¹*(R₁^4)⁻¹) ∧
    K * (r^2 + R₁*(r^3)⁻¹ + ρ*r⁻¹*(R₁^4)⁻¹) ≤ 3*K*ρ^(1/100:ℝ) := by
  obtain ⟨C,c,g⟩ := bad_length P tp.le
  have kp := constant_pos P tp.le c.le dn j.le
  refine ⟨_,kp,?_⟩
  intro X Y f h x y ρ pp pu pt r R₁
  have rp : 0 < r := Real.rpow_pos_of_pos pp _
  have ru : r ≤ 1 := Real.rpow_le_one pp.le pu (by norm_num)
  have eq : r^100 = ρ := by
    unfold r
    rw [←Real.rpow_mul_natCast pp.le]
    norm_num
  have q := quadratic g c.le f h rp ru (eq.le.trans pt) j x y
  rw [eq] at q
  have r₁ : 0 < R₁ := Real.rpow_pos_of_pos pp _
  exact ⟨q,mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) kp.le,
    ComparisonDetails.fork _ kp.le pp pu⟩

end
end CoulombR12.BranchDetails
