import CoulombR12.Repetition.Fixed

/-! Exponential sum with N^σ weights on regular repeated edges. The per-cell factor occurs only in the kept integral. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Repetition
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
variable {V : Type*} {E : Type*} {J : ℕ} {s : ℝ}
variable [DecidableEq V]

variable [Fintype V]

theorem summation
    (D : Finset (Sym2 V)) (Reg : Set (Sym2 V)) (m₁ : ℕ)
    (AllowedE : ∀ {l : ℕ}, (Fin l → Sym2 V) → Prop)
    (AllowedR : (D → ℕ) → Prop)
    (hAllowedR_m1 : ∀ r, AllowedR r →
      m₁ ≤ (Finset.univ.filter fun e : D => e.val ∈ Reg ∧ 1 ≤ r e).card)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (c : Cells (Sym2 V) J) (s : ℝ)
    (z_reg : ℝ≥0∞) (hz_ge1 : 1 ≤ z_reg) (hz_ne_top : z_reg ≠ ⊤)
    (hm_ne_top : ∀ e ∈ D, extraMoment k c s e ≠ ⊤)
    (P : (D → ℝ) → Prop) (hP_meas : MeasurableSet {t : D → ℝ | P t})
    (hP_realized : ∀ (r : D → ℕ) (E : Fin (D.card + ∑ e : D, r e) → Sym2 V)
      (K : D → Fin (D.card + ∑ e : D, r e)),
      AllowedR r → AllowedE E → IsValidRepConfig D r (D.card + ∑ e : D, r e) E K →
      ∀ t ∈ strictOrderedSimplex s (D.card + ∑ e : D, r e), t ∈ nearRegion D c.pivot E K → P (t ∘ K)) :
    (∑' r : {r : D → ℕ // AllowedR r},
      fixedRepWeightedSum D AllowedE k s r.val) ≤
      2 * (2 : ℝ≥0∞) ^ D.card *
        (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * extraMoment k c s e).toReal))) *
        (z_reg⁻¹) ^ m₁ *
        ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
          (∏ e : D, adjusted c k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D t) := by
  let I_kept : ℝ≥0∞ :=
    ∫⁻ t in {t : D → ℝ | (∀ e, t e ∈ Set.Icc 0 s) ∧ P t},
      (∏ e : D, adjusted c k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd D t)
  let RegD : Set D := {e : D | e.val ∈ Reg}
  let m_val : D → ℝ≥0∞ := fun e => extraMoment k c s e.val
  have hz_top : ∀ e : D, (if e ∈ RegD then z_reg else 1) ≠ ⊤ := fun e => by
    split_ifs <;> [exact hz_ne_top; exact ENNReal.one_ne_top]
  let term : (D → ℕ) → ℝ≥0∞ := fun r =>
    2 * (2 : ℝ≥0∞) ^ D.card * (z_reg⁻¹) ^ m₁ * I_kept *
      ∏ e : D, (4 * ((if e ∈ RegD then z_reg else 1) * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞)
  -- Step 1: Bound each `r`-term via `fixed_reps` + `summation_rule_term_algebra`
  have hterm : ∀ r : {r : D → ℕ // AllowedR r},
      fixedRepWeightedSum D AllowedE k s r.val ≤ term r.val := by
    intro ⟨r, hr⟩
    unfold fixedRepWeightedSum
    dsimp only [term]
    have hfix := fixed_reps D AllowedE r (D.card + ∑ e : D, r e) k hk c s P hP_meas
      (fun E K hAE hvalid t ht hnear => hP_realized r E K hr hAE hvalid t ht hnear)
    have hm₁_D : m₁ ≤ (Finset.univ.filter fun e : D => e ∈ RegD ∧ 1 ≤ r e).card := by
      convert hAllowedR_m1 r hr using 2
    have halg := summation_rule_term_algebra D.card m₁ RegD r z_reg hz_ge1 hz_ne_top
      hm₁_D m_val I_kept
    exact (mul_le_mul' le_rfl hfix).trans halg
  -- Step 2: Sum over all `r : D → ℕ` and apply `ennreal_tsum_pi_prod` + `ennreal_tsum_pow_div_factorial`
  have htsum_prod :
      (∑' r : D → ℕ,
        ∏ e : D, (4 * ((if e ∈ RegD then z_reg else 1) * m_val e)) ^ (r e) / ((r e).factorial : ℝ≥0∞)) =
      ∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * extraMoment k c s e).toReal)) := by
    rw [ennreal_tsum_pi_prod (fun (e : D) (m : ℕ) =>
      (4 * ((if e ∈ RegD then z_reg else 1) * m_val e)) ^ m / (m.factorial : ℝ≥0∞))]
    refine Finset.prod_bij (fun (e : D) _ => e.val)
      (fun e _ => e.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ => ?_)
    have hne_top : 4 * ((if e ∈ RegD then z_reg else 1) * m_val e) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (hz_top e) (hm_ne_top e.val e.2))
    rw [ennreal_tsum_pow_div_factorial hne_top, ENNReal.toReal_mul]
    simp [RegD, m_val]
  have h1 : (∑' r : {r : D → ℕ // AllowedR r}, fixedRepWeightedSum D AllowedE k s r.val) ≤
      ∑' r : {r : D → ℕ // AllowedR r}, term r.val := tsum_le_tsum hterm
  have h2 : (∑' r : {r : D → ℕ // AllowedR r}, term r.val) ≤ ∑' r : D → ℕ, term r :=
    tsum_comp_le_tsum_of_injective Subtype.val_injective term
  have h3 : (∑' r : D → ℕ, term r) =
      2 * (2 : ℝ≥0∞) ^ D.card *
        (∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * extraMoment k c s e).toReal))) *
        (z_reg⁻¹) ^ m₁ * I_kept := by
    dsimp only [term]
    rw [ENNReal.tsum_mul_left, htsum_prod]
    set A : ℝ≥0∞ := 2 * (2 : ℝ≥0∞) ^ D.card
    set B : ℝ≥0∞ := (z_reg⁻¹) ^ m₁
    set C : ℝ≥0∞ := ∏ e ∈ D, ENNReal.ofReal (Real.exp (4 * ((if e ∈ Reg then z_reg else 1) * extraMoment k c s e).toReal))
    rw [mul_assoc (A * B) I_kept C, mul_comm I_kept C, ← mul_assoc (A * B) C I_kept,
      mul_assoc A B C, mul_comm B C, ← mul_assoc A C B]
  exact (h1.trans h2).trans_eq h3

end
end CoulombR12.Repetition
