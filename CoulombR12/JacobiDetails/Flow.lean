import CoulombR3.Section3.CoordinatesBase

/-! Linearised equations on the closed common prefix, with vanishing exterior data and the diagonal index removed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.JacobiDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Diagonal Orbit Coordinates
set_option synthInstance.maxSize 8192
variable {n : ℕ} {P Q : GroupSystem n} {V : Set (Fin n)}

def motion (T : Twin P Q) (y : State n) (t : ℝ) := evolution T.ha T.whole t y

theorem initial (T : Twin P Q) (y : State n) : motion T y 0 = y := by
  rw [motion, Orbit.start,ContinuousLinearMap.id_apply]

theorem evolution_law (T : Twin P Q) (y : State n) {t : ℝ} (ht : t ∈ Icc 0 (duration P Q)) :
    HasDerivWithinAt (motion T y) (T.whole ⟨t,ht⟩ (motion T y t)) (Icc 0 (duration P Q)) t := by
  have c : Continuous (motion T y) := cont_curve T.ha (solve T.ha T.whole y)
  have d := (cont_curve T.ha T.whole).clm_apply c
  have i := intervalIntegral.integral_hasDerivAt_right
    (d.intervalIntegrable 0 t) d.aestronglyMeasurable.stronglyMeasurableAtFilter d.continuousAt
  rw [at_curve T.ha T.whole ht] at i
  exact ((i.const_add y).hasDerivWithinAt).congr
    (fun _ h => evolves T.ha T.whole y h) (evolves T.ha T.whole y ht)

def System (T : Twin P Q) (V : Set (Fin n)) (z : ℝ → State n) : Prop :=
  (∀ j ∉ V, z 0 j = 0) ∧
  (∀ i j : Fin n, i ≠ j → ∀ t : Seg (duration P Q), ‖T.block i j t‖ ≤ T.K s(i,j) t) ∧
  ∀ (i : Fin n) (t : ℝ) (ht : t ∈ Icc 0 (duration P Q)),
    HasDerivWithinAt (fun r => (z r i).1) (z t i).2 (Icc 0 (duration P Q)) t ∧
    HasDerivWithinAt (fun r => (z r i).2)
      (∑ j ∈ Finset.univ.erase i, T.block i j ⟨t,ht⟩ ((z t i).1 - (z t j).1))
      (Icc 0 (duration P Q)) t

theorem fullvar (T : Twin P Q) (y : State n) (zero : ∀ i ∉ V, y i = 0) :
    System T V (motion T y) := by
  refine ⟨by rwa [initial],fun i j ne => (T.dominates i j ne).2,fun i t ht => ?_⟩
  have d := evolution_law T y ht
  have a := (pos i).hasFDerivAt.comp_hasDerivWithinAt t d
  have b := (vel i).hasFDerivAt.comp_hasDerivWithinAt t d
  change HasDerivWithinAt _ (T.whole ⟨t,ht⟩ (motion T y t) i).1 _ _ at a
  change HasDerivWithinAt _ (T.whole ⟨t,ht⟩ (motion T y t) i).2 _ _ at b
  rw [T.whole_val] at a b
  refine ⟨a,?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),show diff (motion T y t) i i = 0 from
    sub_self _,map_zero,zero_add] at b
  exact b

end
end CoulombR12.JacobiDetails
