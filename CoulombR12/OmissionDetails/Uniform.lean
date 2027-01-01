import CoulombR12.OmissionDetails.Physical

/-! The omitted exponent cannot dominate the remaining tree on a small hit. The small-o statements are uniform in the orbit, scale bin, and deletion. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OmissionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles
open Filter Asymptotics
variable {n : ℕ} {N p Q w L U C x y τ ψ b δ G G₀ d lam ε r M μ a : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {A : Graph.Settings}
    {B : VlasovBackground} {cal : Calibration B}

theorem vanish (C r : ℝ) (small : τ < ψ/100) :
    Tendsto (fun N : ℝ => C*Real.log N^r*N^(τ-ψ/100)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop r (sub_pos.mpr small)).tendsto_div_nhds_zero
  have u := h.const_mul C
  rw [mul_zero] at u
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  rw [show τ-ψ/100 = -(ψ/100-τ) by ring,Real.rpow_neg hn.le,div_eq_mul_inv,mul_assoc]

theorem uniform (cal : Calibration B) (A : Graph.Settings) (small : τ < A.ψ/100)
    (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {n : ℕ} {P : GroupSystem n} {e : LocalEdge P}, P.N = N →
      cal.Applies e → primary e ≤ P.N^(-A.ψ/100) → ∀ y : ℝ, P.N^y ≤ Dates.mass B A e →
        radius P.N y τ < ε*impact e := by
  filter_upwards [eventually_ge_atTop (3:ℝ),
    (vanish (fee cal A) (3/2) small).eventually (gt_mem_nhds ep)]
    with N hn h n P e z app peak y dy
  subst N
  have pp : 0 < impact e := by obtain ⟨F,_⟩ := app;exact F.p_pos
  exact (div_lt_iff₀ pp).mp ((ratio cal A hn app dy peak τ).trans_lt h)

theorem forced (cal : Calibration B) (A : Graph.Settings) (small : τ < A.ψ/100)
    (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {n : ℕ} {P : GroupSystem n} {e : LocalEdge P}, P.N = N →
      cal.Applies e → primary e ≤ P.N^(-A.ψ/100) → ∀ x y p : ℝ,
      P.N^y ≤ Dates.mass B A e → ε*impact e ≤ p → p < radius P.N (max x y) τ → y < x := by
  filter_upwards [uniform cal A small ep] with N h n P e z app peak x y p dy low short
  by_contra! c
  rw [max_eq_right c] at short
  exact (h z app peak y dy).not_ge (low.trans short.le)

theorem perturbation (small : τ < 4*lam) (sp : τ < 1/3) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ x y : ℝ, x ≤ 1-8*lam → y ≤ 1/3 →
      radius N (max x y) τ < ε := by
  let d := min (4*lam-τ) (1/3-τ)
  have dp : 0 < d := lt_min (sub_pos.mpr small) (sub_pos.mpr sp)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_neg_atTop dp).eventually (gt_mem_nhds ep)] with N hn h x y u v
  rw [exponent (zero_lt_one.trans_le hn)]
  refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn ?_) h
  rcases max_choice x y with k|k
  · linarith [show d ≤ 4*lam-τ from min_le_left ..]
  linarith [show d ≤ 1/3-τ from min_le_right ..]

end
end CoulombR12.OmissionDetails
