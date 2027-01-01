import CoulombR12.ScatteringLaw.Kernel

/-! Averaging the joint phase before disintegration of the radial variable. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteringLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Scattering
variable {N t u Q H c C p A B R T : ℝ} {x y v w : R3} {z : PhasePoint} {k : Bool}

open Rotation (SO haar)
variable {f : R3 → ℝ≥0∞} {a : ℝ → ℝ≥0∞}

lemma rotate (R : ℝ) (hn : 0 < N) (k : Bool) (p : Measurable a) (m : Measurable f)
    (g : SO) :
    (∫⁻ z, kernel R a z * f (act g (jump N k z))) =
      ∫⁻ z, kernel R a z * f (jump N k z) := by
  have b : Measurable (fun z => kernel R a z * f (jump N k z)) :=
    (kernel_meas p R).mul (m.comp (jump_meas hn k))
  simpa only [kernel_rot,equivariant hn] using
    (Isometries.preserves (act g) (act g)).lintegral_comp b

set_option maxHeartbeats 400000 in
lemma radialize (R : ℝ) (hn : 0 < N) (k : Bool) (p : Measurable a) (m : Measurable f) :
    (∫⁻ z, kernel R a z * f (jump N k z)) =
      ∫⁻ z, kernel R a z * profile f ‖jump N k z‖ := by
  have j : Measurable (fun z : PhasePoint × SO => (jump N k z.1,z.2)) :=
    ((jump_meas hn k).comp measurable_fst).prodMk measurable_snd
  have l := (m.comp joint.measurable).comp j
  have h := ((kernel_meas p R).comp (show Measurable (@Prod.fst PhasePoint SO) from measurable_fst)).mul l
  have v (w : R3) : Measurable (fun g => f (act g w)) :=
    m.comp ((Rotation.orbit w).comp (show Measurable (fun g : SO => g⁻¹)
      from continuous_inv.measurable))
  simp_rw [prof_eq m,average,←lintegral_const_mul _ (v _)]
  rw [lintegral_lintegral_swap (f:=fun z g => kernel R a z * f (act g (jump N k z)))
    h.aemeasurable]
  simp_rw [rotate R hn k p m]
  simp

end
end CoulombR12.ScatteringLaw
