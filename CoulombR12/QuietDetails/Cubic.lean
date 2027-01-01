import CoulombR12.MixedDetails.Kicks
import CoulombR12.Mixed.Physical

/-! Optimizing the near/far split gives the actual cubic-root bound on every subprefix without any group constants. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.QuietDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {k : ℕ} {P : GroupSystem k} {N D Tbar s A H : ℝ}
    {B : VlasovBackground} {p : LocalTestParams}
set_option synthInstance.maxSize 8192

lemma split (np : 0 < N) (dp : 0 < D) (du : D ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r * D + (N*r^2)⁻¹ ≤ 2*(D/N)^((1:ℝ)/3) := by
  let x := (D/N)^((1:ℝ)/3)
  have xp : 0 < x := by unfold x; positivity
  have cube : x^3 = D/N := by
    unfold x
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    norm_num
  have eq : (N*(x/D)^2)⁻¹ = D*x := by
    have c := (eq_div_iff np.ne').mp cube
    field_simp
    nlinarith [c]
  refine ⟨x/D,by positivity,?_⟩
  rw [eq,div_mul_cancel₀ _ dp.ne']
  change x + D*x ≤ 2*x
  nlinarith

theorem positive (e : LocalEdge P) (h0 : P.t₀ = 0) (bt : 0 < Tbar) :
    0 < (e.dStar Tbar).real univ := by
  have hr := regular e h0 le_rfl
  rw [LocalEdge.dStar,P.pulseDStarMeasure_real_univ _ _ h0 hr.pos bt]
  have hx := hr.pos 0 ⟨le_rfl,h0 ▸ P.ht⟩
  have hq := P.qScale_pos_of_r_pos hx
  have hn := P.hN
  apply add_pos_of_pos_of_nonneg (by positivity)
  apply mul_nonneg (by positivity)
  exact integral_nonneg fun t => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)

theorem cubic (e : LocalEdge P) (h0 : P.t₀ = 0) (bt : 0 < Tbar)
    (hs : s ≤ P.t₁) (ht : P.t₁ ≤ 1) (du : (e.dStar Tbar).real univ ≤ 1) :
    impulse P.N s (Repeat.radius e) ≤ 2*((e.dStar Tbar).real univ/P.N)^((1:ℝ)/3) := by
  obtain ⟨r,rp,u⟩ := split P.hN (positive e h0 bt) du
  exact (cutoff e h0 hs ht rp).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (mass_weak e h0 bt) rp.le) le_rfl).trans u)

end
end CoulombR12.QuietDetails
