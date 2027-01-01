import CoulombR12.Returns.Neighborhood

/-! Three compact neighbourhoods with strict interior inclusions and uniform spatial buffers in phase space. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClassDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

open Returns
variable {μ : Measure PhasePoint} {W : Weights} (S : Threshold W μ)
  {p : PhasePoint → ℝ} {n j : ℕ}

/-- A whole closed ball around every point of the previous layer lies in the next. -/
theorem buffer (z : PhasePoint) (hz : z ∈ S.layer p n c j) :
    closedBall z (c*S.s n) ⊆ S.layer p n c (j+1) :=
  fun _ hw => S.next_layer hz (mem_closedBall.mp hw)

theorem inside (cp : 0 < c) :
    S.layer p n c j ⊆ interior (S.layer p n c (j+1)) := by
  intro z hz
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds z (mul_pos cp (S.pos n))) (buffer S z hz))

/-- The three compact neighbourhoods in the launch tests use a single constant c at every N. -/
theorem compact_gaps (hp : HasCompactSupport p) :
    ∃ c > 0, ∀ n : ℕ,
      S.core p n ⊆ interior (S.layer p n c 1) ∧
      S.layer p n c 1 ⊆ interior (S.layer p n c 2) ∧
      S.layer p n c 2 ⊆ interior (S.layer p n c 3) ∧
      (∀ j : ℕ, j < 3 → ∀ z ∈ S.layer p n c j,
        closedBall z (c*S.s n) ⊆ S.layer p n c (j+1)) ∧
      (∀ j : ℕ, j ≤ 3 → IsCompact (S.layer p n c j) ∧
        ∀ z ∈ S.layer p n c j, S.s n / 2 ≤ W.θ z ∧ S.s n / 2 ≤ W.Γ z) := by
  obtain ⟨c,cp,g⟩ := S.layers hp 3
  refine ⟨c,cp,fun n => ⟨?_,inside S cp,inside S cp,
    fun _ _ z h => buffer S z h,fun j hj => ⟨S.compact_layer hp n c j,g n j hj⟩⟩⟩
  rw [←S.start_layer p n c]
  exact inside S cp

end
end CoulombR12.ClassDetails
