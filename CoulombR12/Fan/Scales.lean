import CoulombR3.Section2.FanProof

/-! Coarse powers of R12, with the factor η = 10⁻¹⁸. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


/-- `γ₀ = 10⁻²⁵`. -/
noncomputable def γ₀ : ℝ := 10 ^ (-(25 : ℤ))

/-- `β₀ = γ₀ / 2`. -/
noncomputable def β₀ : ℝ := γ₀ / 2

/-- `α₀ = 10⁻⁵ β₀`. -/
noncomputable def α₀ : ℝ := β₀ / 10 ^ (5 : ℕ)

/-- `m₀ = ⌈12 / β₀⌉ = 240000000000000000000000000`. -/
def m₀ : ℕ := 240000000000000000000000000

lemma γ₀_pos : 0 < γ₀ := by
  unfold γ₀
  positivity

lemma β₀_pos : 0 < β₀ := by
  unfold β₀
  exact div_pos γ₀_pos (by norm_num)

lemma α₀_pos : 0 < α₀ := by
  unfold α₀
  exact div_pos β₀_pos (by norm_num)

lemma m₀_eq_ceil : m₀ = Nat.ceil (12 / β₀) := by
  have hβ : β₀ = 1 / 20000000000000000000000000 := by
    unfold β₀ γ₀
    norm_num
  rw [hβ]
  norm_num [m₀]

/-- The gap used in Step 1: `(β₀ / 2 - 301 α₀) m₀ > 2`. -/
theorem exponent_gt_two : 2 < (β₀ / 2 - 301 * α₀) * (m₀ : ℝ) := by
  have hβ : β₀ = 1 / 20000000000000000000000000 := by
    unfold β₀ γ₀
    norm_num
  have hα : α₀ = β₀ / 100000 := by
    unfold α₀
    norm_num
  rw [hα, hβ]
  norm_num [m₀]

lemma one_le_m₀ : 1 ≤ m₀ := by
  rw [m₀]
  norm_num
def ExtendedTree {N : ℕ} (w : Fin N → Fin N → ℝ)
    (hw : ∀ i j, w i j = w j i) (R : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ 302 * m₀ + 1 →
    ∀ (Gr : SimpleGraph (Fin m)) (φ : Fin m → Fin N),
      Function.Injective φ → Gr.IsTree →
        weightTreeProduct w hw Gr φ ≤ R

theorem tree_false
    {ι : Type*} [DecidableEq ι] (N : ℝ) (hN : 1 < N)
    (D S : Finset ι) (w : ι → ℝ)
    (hS : S ⊆ D) (hSc : m₀ ≤ 2 * S.card) (hDc : D.card ≤ 301 * m₀)
    (hstrong : ∀ e ∈ S, N ^ β₀ ≤ w e)
    (hpresent : ∀ e ∈ D, N ^ (-α₀) ≤ w e)
    (hprod : ∏ e ∈ D, w e ≤ N ^ (2 : ℝ)) : False := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hpresent' : ∀ e ∈ D \ S, N ^ (-α₀) ≤ w e :=
    fun e he => hpresent e (Finset.mem_sdiff.mp he).1
  have hlow := tree_weight_lower N β₀ α₀ D S w hN0 β₀_pos.le α₀_pos.le
    hS hstrong hpresent'
  have hScR : (m₀ : ℝ) / 2 ≤ (S.card : ℝ) := by
    have hcast : (m₀ : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hSc
    linarith
  have hDS : ((D \ S).card : ℝ) ≤ (301 * m₀ : ℝ) := by
    have hsub : (D \ S).card ≤ D.card :=
      Finset.card_le_card (Finset.sdiff_subset (s := D) (t := S))
    exact_mod_cast hsub.trans hDc
  have hExp : (2 : ℝ) < β₀ * (S.card : ℝ) + (-α₀) * ((D \ S).card : ℝ) := by
    have hbase : (2 : ℝ) < (β₀ / 2 - 301 * α₀) * (m₀ : ℝ) := exponent_gt_two
    have hSle : β₀ * ((m₀ : ℝ) / 2) ≤ β₀ * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hScR β₀_pos.le
    have hDle : (-α₀) * (301 * m₀ : ℝ) ≤ (-α₀) * ((D \ S).card : ℝ) :=
      mul_le_mul_of_nonpos_left hDS (neg_nonpos.mpr α₀_pos.le)
    have hrewrite : (β₀ / 2 - 301 * α₀) * (m₀ : ℝ) =
        β₀ * ((m₀ : ℝ) / 2) + (-α₀) * (301 * m₀ : ℝ) := by ring
    linarith
  have hgt : N ^ (2 : ℝ) <
      N ^ (β₀ * (S.card : ℝ) + (-α₀) * ((D \ S).card : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt hN hExp
  exact not_lt.mpr hprod (lt_of_lt_of_le hgt hlow)

def η : ℝ := 1 / 10^18
def inner (N : ℝ) := N ^ (-(1 / 2 : ℝ) + 2 * γ₀)
def scale (N : ℝ) := N ^ (-(1 / 2 : ℝ) + 3 * γ₀)
theorem inner_pos {N : ℝ} (p : 0 < N) : 0 < inner N := Real.rpow_pos_of_pos p _
theorem scale_pos {N : ℝ} (p : 0 < N) : 0 < scale N := Real.rpow_pos_of_pos p _
theorem γ₀_eq : γ₀ = 10 ^ (-(7 : ℤ))*η := by norm_num [γ₀,η]
theorem η_pos : 0 < η := by norm_num [η]

end
end CoulombR12.Fan
