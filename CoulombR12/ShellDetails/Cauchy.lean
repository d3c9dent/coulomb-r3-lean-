import CoulombR12.ShellDetails.Integrals

/-! The first and the last inequalities of the shell computation for the square of the inverse-square test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShellDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails ConcentrationDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]
variable {J : Set ℝ} {Y U : ℝ → R3}

theorem geometric (R : ℝ) :
    0 < ∑ k ∈ indices R, probeShellQ k ∧ ∑ k ∈ indices R, probeShellQ k ≤ 2 := by
  constructor
  · exact Finset.sum_pos (fun k _ => probeShellQ_pos k) ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have e (n : ℕ) : ∑ k ∈ Finset.range n, probeShellQ k = 2-2*probeShellQ n := by
    induction n with
    | zero => simp [probeShellQ]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,probeShellQ_succ]
      ring
  unfold indices
  rw [e]
  exact sub_le_self _ (mul_nonneg (by norm_num) (probeShellQ_pos _).le)

theorem schwarz (e : Regular s R J X V Y U) :
    probeRawIntegral X Y (window s R J X V Y U) 2 ^ 2 ≤
      2 * ∑ k ∈ indices R, probeRawIntegral X Y (part s R J X V Y U k) 2 ^ 2 / probeShellQ k := by
  let f := fun k => probeRawIntegral X Y (part s R J X V Y U k) 2
  have i := (raw_int e.x e.v e.y e.u e.rp 2).mono_set (show window s R J X V Y U ⊆
    probeSingleDomain X V Y U R s from inter_subset_right)
  have eq : probeRawIntegral X Y (window s R J X V Y U) 2 = ∑ k ∈ indices R, f k :=
    split e i
  rw [eq]
  obtain ⟨p,b⟩ := geometric R
  have cs := Finset.sq_sum_div_le_sum_sq_div (indices R) f (g:=probeShellQ)
    (fun k _ => probeShellQ_pos k)
  refine ((div_le_iff₀ p).mp cs).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun k _ =>
    div_nonneg (sq_nonneg _) (probeShellQ_pos _).le)

theorem compare (e : Regular s R J X V Y U) :
    (∑ k ∈ indices R, probeRawIntegral X Y (part s R J X V Y U k) 3 / probeShellQ k ^ 2) ≤
      ∫ t in window s R J X V Y U, weighted R X V Y U t := by
  have i := moment_int e
  rw [split e i]
  refine Finset.sum_le_sum fun k _ => ?_
  unfold probeRawIntegral
  rw [←integral_div]
  have l : part s R J X V Y U k ⊆ probeSingleDomain X V Y U R s :=
    (sub k).trans inter_subset_right
  refine setIntegral_mono_on (((raw_int e.x e.v e.y e.u e.rp 3).mono_set l).div_const _)
    (i.mono_set (sub k)) (piece e k) ?_
  intro t ht
  unfold weighted
  rw [div_eq_mul_inv,mul_comm]
  have p := probeB_pos e.rp V U t
  have d := probeR_nonneg X Y t
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ p.le ht.2.1.2.2 _)) (by positivity)

end
end CoulombR12.ShellDetails
