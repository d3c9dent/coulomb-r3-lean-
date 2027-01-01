import CoulombR12.RemarkDetails.Price

/-! One common N threshold for all the bounded products of (avg:pair). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RemarkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
variable {T R d γ : ℝ}

open Returns
variable {P : Density T} {μ : Measure PhasePoint} {w : Weights}
    {A m δ : ℝ} {B : ℕ}

/-- The finite product convention after (avg:pair). There is one
threshold for every choice of lags from L, even with repetitions, and
every sequence of at most B radii and restrictions. B is fixed before
the threshold, so this result does not give a separate loss on every
edge of a growing tree. -/
theorem finite_product (h : returnCondition w P) (S : Threshold w μ)
    (hr : 0 < R) (L : Finset ℝ) (hd : ∀ d ∈ L, 0 < d)
    (ha : 0 < A) (hm : 0 < m) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ B → ∀ (l r : Fin j → ℝ) (K : Fin j → Set PhasePoint),
      (∀ i, l i ∈ L) → (∀ i, (n:ℝ)^(-A) ≤ r i) →
      (∀ i, ∀ z ∈ K i, S.s n / 2 ≤ w.Γ z) →
        (∏ i, (tests T R (l i)).real (restricted P (K i) (r i))) ≤
          (n:ℝ)^(m/2) * ∏ i, (r i)^3 := by
  let δ := m/2/((B:ℝ)+1)
  have p : 0 < δ := by unfold δ; positivity
  have a := (Filter.eventually_all_finite L.finite_toSet).mpr
    (fun d k => one_use h S hr (hd d k) ha p)
  filter_upwards [a,eventually_ge_atTop 1] with n cost hn j size l r K ok rlo mass
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := zero_lt_one.trans_le np
  have rp (i : Fin j) : 0 < r i := (Real.rpow_pos_of_pos pos _).trans_le (rlo i)
  calc
    _ ≤ ∏ i, ((n:ℝ)^δ * (r i)^3) := Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg)
        (fun i _ => cost (l i) (ok i) (K i) (mass i) (r i) (rlo i))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        ← Real.rpow_mul_natCast pos.le]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => pow_nonneg (rp i).le _)
      apply Real.rpow_le_rpow_of_exponent_le np
      have s : (j:ℝ) ≤ (B:ℝ) + 1 := (show (j:ℝ) ≤ B by exact_mod_cast size).trans
        (le_add_of_nonneg_right zero_le_one)
      exact (mul_le_mul_of_nonneg_left s p.le).trans_eq
        (div_mul_cancel₀ _ (by positivity : (B:ℝ)+1 ≠ 0))

end
end CoulombR12.RemarkDetails
