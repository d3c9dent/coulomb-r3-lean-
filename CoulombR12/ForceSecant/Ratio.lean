import CoulombR12.ForceSecant.Outside

/-! A relative error of order 1/log N for the shift due to a strong incident edge. The estimate is zero when no such edge exists. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceSecant
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}

def prefactor (B : VlasovBackground) (β : ℝ) :=
  Real.exp (B.L0*B.T) * ((bulkK0 β:ℝ)*bulkTraceConst B β)
def ratio (B : VlasovBackground) (β : ℝ) :=
  prefactor B β * Real.sqrt (bulkTraceConst B β)

theorem prefactor_nn (B : VlasovBackground) (β : ℝ) : 0 ≤ prefactor B β := by
  have h := bulkTraceConst_pos B β
  unfold prefactor
  positivity

theorem delta_nn (B : VlasovBackground) (β W : ℝ) (n : ℕ) : 0 ≤ delta B β W n := by
  unfold delta
  split
  · exact mul_nonneg (prefactor_nn B β) (Real.sqrt_nonneg _)
  · exact le_rfl

theorem ratio_bound (np : 1 < n) (a1 : A ≤ 1) (rp : 0 < r) (wn : 0 ≤ w) (wp : 0 ≤ W)
    (inv : r⁻¹ ≤ Real.sqrt (bulkTraceConst B β)*Real.sqrt (A*n*probeLog n*w))
    (small : (n:ℝ)^β < W → w*W < probeLog n ^ (-4:ℝ)) :
    delta B β W n ≤ ratio B β/probeLog n * r := by
  have l := probeLog_pos np
  have p := prefactor_nn B β
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases c : (n:ℝ)^β < W
  · have x : r⁻¹ ≤ Real.sqrt (bulkTraceConst B β)*Real.sqrt (1*(n:ℝ)*probeLog n*w) :=
      inv.trans (by gcongr)
    have z := delta_le_eps_r zero_le_one l h wp wn rp (Real.sqrt_nonneg _) p x (small c).le
    rw [delta,ite_eq_left c]
    simpa only [one_mul,mul_one,ratio,prefactor] using z
  rw [delta,ite_eq_right c]
  unfold ratio
  positivity

theorem compare {x y z : R3} (small : u ≤ R) (qR : 10*R ≤ ‖x-z‖)
    (d : ‖y-z‖ ≤ u + D) (d' : D ≤ L * ‖x-y‖) (ln : 0 ≤ L) (ls : L ≤ 1/4) :
    |‖x-y‖ - ‖x-z‖| ≤ u + L * ‖x-y‖ ∧
    ‖x-z‖ / 2 ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 2*‖x-z‖ := by
  have h := d.trans (add_le_add le_rfl d')
  have e := norm_sub_le_norm_sub_add_norm_sub x y z
  have g := norm_sub_le_norm_sub_add_norm_sub x z y
  rw [norm_sub_rev z y] at g
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,
    cutoff_ratio_of_shift (norm_nonneg _) (norm_nonneg _) qR small ln ls e g h⟩

end
end CoulombR12.ForceSecant
