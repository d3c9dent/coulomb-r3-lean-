import CoulombR12.Convergence.Theorem

/-! Uniform empirical convergence and growing marginal orders in the introduction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Consequences
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Particles
open CoulombR3.Section4.Main (iid SolvesA RatesOn OnEvent W₂ variation MomentLimit PathLimit)
open CoulombR3.Section4.MeanField
open Asymptotics
variable {n k : ℕ} {T ε C d : ℝ} {P : Density T} {Φ : ℝ → PhasePoint → PhasePoint}
    {f₀ : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}

lemma small (C : ℝ) (dp : 0 < d) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^(-d)) atTop (𝓝 0) := by
  simpa only [mul_zero,Function.comp_apply] using
    ((tendsto_rpow_neg_atTop dp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C

/-- The time supremum of W₂ converges to zero in probability. -/
theorem empirical [IsProbabilityMeasure (phaseDensity f₀)] (tp : 0 ≤ T)
    (q : RatesOn f₀ f Φ T ε) (δ : ℝ) (dp : 0 < δ) :
    Tendsto (fun n => (iid f₀ n).real {x | δ ≤ bulkSupOn (W₂ f x) T}) atTop (𝓝 0) := by
  obtain ⟨d,c,C,hd,_,_,a,_⟩ := q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (small C hd)
    (Eventually.of_forall fun n => measureReal_nonneg)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (small C (by norm_num : (0:ℝ) < 1/6)).eventually (gt_mem_nhds dp)] with n np u
  obtain ⟨E,m,b,h⟩ := a _ np
  apply le_trans (b:=(iid f₀ n).real Eᶜ)
  · refine measureReal_mono ?_
    intro x hx e
    have s := CoulombR3.Section4.Energy.sup_le (F:=W₂ f x) tp
      (fun t ht => ((h x e).wasserstein t ht).2)
    exact (not_lt_of_ge hx) (s.trans_lt u)
  rw [probReal_compl_eq_one_sub m]
  linarith

/-- A growing marginal size is fixed independently of the radius exponent
in (W). In the specified little-o range the time-uniform bound vanishes. -/
theorem growing (q : RatesOn f₀ f Φ T ε) (m : ℕ → ℕ)
    (h : (fun n => (m n:ℝ)) =o[atTop] fun n => (n:ℝ)^((1-ε)/2))
    (δ : ℝ) (p : 0 < δ) : ∀ᶠ n : ℕ in atTop, 1 ≤ m n → ∀ u : m n ≤ n,
      bulkSupOn (variation f₀ f u) T < δ := by
  obtain ⟨d,c,C,hd,_,_,_,a⟩ := q
  have v := (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    exact fun z => False.elim ((by positivity : (n:ℝ)^((1-ε)/2) ≠ 0) z))).mp h
  have b : Tendsto (fun n : ℕ => C*(n:ℝ)^(-d)+C*Real.sqrt ((m n:ℝ)/(n:ℝ)^((1-ε)/2)))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using
      (small C hd).add (v.sqrt.const_mul C)
  filter_upwards [b.eventually (gt_mem_nhds p)] with n hn mp u
  apply lt_of_le_of_lt (a n (m n) mp u)
  rw [show -(1/2:ℝ)+ε/2 = -((1-ε)/2) by ring,Real.rpow_neg (Nat.cast_nonneg n) ((1-ε)/2),
    ← div_eq_mul_inv]
  exact hn

end
end CoulombR12.Consequences
