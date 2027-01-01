import CoulombR12.Jump.Leg

/-! The signed two-half impulse in R12 passage:eq:jump, with the incoming snapshot and the outgoing errors. The two orientations are independent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

def side (j τ H t : ℝ) := (j = τ + H ∧ j ≤ t) ∨ (j = τ - H ∧ t ≤ j)

theorem splice {A B t₀ b τ j j' H η L K : ℝ}
    {field : ℝ → R3 → R3} {force : ℝ → R3}
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ht₀ : t₀ ∈ Icc A B) (hb : b ∈ Icc A B) (hτ : τ ∈ Icc A B)
    (hside : side j τ H t₀) (hother : side j' τ H b)
    (hi : IntegrableOn force (Icc A B)) (hI : ∫ u in Icc A B, ‖force u‖ ≤ K)
    (htail : ∫ u in {u ∈ Icc A B | H ≤ |u - τ|}, ‖force u‖ ≤ K * H)
    (hLip : ∀ t ∈ Icc A B, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (P : RoughLeg (Icc A B) field (fun t => -force t))
    (Z : RoughLeg (Icc A B) field force)
    (U V : RoughLeg (Icc A B) field 0)
    (u : R3) (hxentry : U.x t₀ = P.x t₀) (hventry : U.v t₀ = P.v t₀)
    (hxjump : ‖Z.x τ - P.x τ‖ ≤ η) (hvjump : Z.v τ - P.v τ = u)
    (hxlaunch : V.x τ = U.x τ)
    (hvlaunch : V.v τ = U.v τ + (u + (∫ t in τ..j, force t) + ∫ t in τ..j', force t)) :
    let D := B - A
    let G := Real.exp (D * (1 + L))
    ‖P.x τ - U.x τ‖ ≤ (K * H + K * H * (D + 2)) * G ∧
    ‖Z.x b - V.x b‖ + ‖Z.v b - V.v b‖ ≤
      ((K * H + K * H * (D + 2)) * G + η + K * H * (D + 2)) * G + K * H := by
  dsimp only
  let D := B - A
  let G := Real.exp (D * (1 + L))
  let C := K * H * (D + 2)
  let err := (K * H + C) * G
  have hD : 0 ≤ D := sub_nonneg.mpr (ht₀.1.trans ht₀.2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hErr : 0 ≤ err := by dsimp [err, G]; positivity
  have hPa : uIcc t₀ τ ⊆ Icc A B := uIcc_subset_Icc ht₀ hτ
  have hZb : uIcc τ b ⊆ Icc A B := uIcc_subset_Icc hτ hb
  have hPj : j ∈ uIcc t₀ τ := by
    rcases hside with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩
    · rw [uIcc_of_ge (show τ ≤ t₀ by linarith)]
      exact ⟨by linarith, h₁⟩
    · rw [uIcc_of_le (show t₀ ≤ τ by linarith)]
      exact ⟨h₁, by linarith⟩
  have hZj : j' ∈ uIcc τ b := by
    rcases hother with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩
    · rw [uIcc_of_le (show τ ≤ b by linarith)]
      exact ⟨by linarith, h₂⟩
    · rw [uIcc_of_ge (show b ≤ τ by linarith)]
      exact ⟨h₂, by linarith⟩
  have hjs : j ∈ Icc A B := hPa hPj
  have hpt (t : ℝ) (ht : t ∈ uIcc t₀ τ) :
      ‖∫ u in t..j, force u‖ ≤ K ∧ (H ≤ |t - τ| → ‖∫ u in t..j, force u‖ ≤ K * H) := by
    apply impulse hi hjs (hPa ht) hI htail
    rcases hside with ⟨hj, h₁⟩ | ⟨hj, h₁⟩
    · rw [uIcc_of_ge (show τ ≤ t₀ by linarith)] at ht
      exact Or.inl ⟨hj, ht.1⟩
    · rw [uIcc_of_le (show t₀ ≤ τ by linarith)] at ht
      exact Or.inr ⟨hj, ht.2⟩
  have hj' : j' ∈ Icc A B := hZb hZj
  have hzt (t : ℝ) (ht : t ∈ uIcc τ b) :
      ‖∫ u in t..j', force u‖ ≤ K ∧ (H ≤ |t - τ| → ‖∫ u in t..j', force u‖ ≤ K * H) := by
    apply impulse hi hj' (hZb ht) hI htail
    rcases hother with ⟨hj, h₂⟩ | ⟨hj, h₂⟩
    · rw [uIcc_of_le (show τ ≤ b by linarith)] at ht
      exact Or.inl ⟨hj, ht.1⟩
    · rw [uIcc_of_ge (show b ≤ τ by linarith)] at ht
      exact Or.inr ⟨hj, ht.2⟩
  have hdist₀ : H ≤ |t₀ - τ| := by
    rcases hside with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (by linarith : H ≤ t₀ - τ).trans (le_abs_self _)
    · exact (by linarith : H ≤ -(t₀ - τ)).trans (neg_le_abs _)
  have hdistb : H ≤ |b - τ| := by
    rcases hother with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (by linarith : H ≤ b - τ).trans (le_abs_self _)
    · exact (by linarith : H ≤ -(b - τ)).trans (neg_le_abs _)
  have hEnl (x y : ℝ) (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) :
      K * H * (|y - x| + 2) ≤ C ∧ Real.exp (|y - x| * (1 + L)) ≤ G := by
    have hh : |y - x| ≤ D := abs_le.mpr ⟨by dsimp [D]; linarith [hx.2, hy.1],
      by dsimp [D]; linarith [hx.1, hy.2]⟩
    exact ⟨mul_le_mul_of_nonneg_left (add_le_add_left hh 2) (by positivity),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh (by positivity))⟩
  have hPaHyp := corrected (τ := τ) hH hL hK (mul_nonneg hK hH)
    (P.restrict hPa) (U.restrict hPa) hPj (hi.neg.mono_set hPa)
    (fun t ht => hLip t (hPa ht))
    (fun t ht _ => by simpa only [intervalIntegral.integral_neg, norm_neg] using (hpt t ht).1)
    (fun t ht h => by simpa only [intervalIntegral.integral_neg, norm_neg] using (hpt t ht).2 h.le)
    (by
      change ‖P.x t₀ - U.x t₀‖ + ‖P.v t₀ + (∫ u in t₀..j, -force u) - U.v t₀‖ ≤ _
      rw [hxentry, hventry, sub_self, norm_zero, zero_add, add_sub_cancel_left,
        intervalIntegral.integral_neg, norm_neg]
      exact (hpt t₀ left_mem_uIcc).2 hdist₀)
  let I := ∫ u in τ..j, force u
  have hPaErr : ‖P.x τ - U.x τ‖ + ‖P.v τ - I - U.v τ‖ ≤ err := by
    obtain ⟨hc, hg⟩ := hEnl t₀ τ ht₀ hτ
    have hh := mul_le_mul (add_le_add_right hc _) hg (Real.exp_nonneg _) (by positivity : 0 ≤ K * H + C)
    exact (by
      simpa only [RoughLeg.restrict, intervalIntegral.integral_neg, ← sub_eq_add_neg, I]
        using hPaHyp : ‖P.x τ - U.x τ‖ + ‖P.v τ - I - U.v τ‖ ≤ _).trans hh
  refine ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hPaErr,?_⟩
  let I' := ∫ u in τ..j', force u
  have hVsplice : Z.v τ + I' - V.v τ = P.v τ - I - U.v τ := by
    rw [hvlaunch, ← hvjump]
    dsimp [I,I']
    abel
  have hZstart : ‖Z.x τ - V.x τ‖ + ‖Z.v τ + I' - V.v τ‖ ≤ err + η := by
    rw [hxlaunch, hVsplice]
    have hh : ‖Z.x τ - U.x τ‖ ≤ ‖Z.x τ - P.x τ‖ + ‖P.x τ - U.x τ‖ := norm_sub_le_norm_sub_add_norm_sub ..
    linarith only [hh, hxjump, hPaErr]
  have hZcmp := corrected (τ := τ) hH hL hK (add_nonneg hErr hη)
    (Z.restrict hZb) (V.restrict hZb) hZj (hi.mono_set hZb)
    (fun t ht => hLip t (hZb ht)) (fun t ht _ => (hzt t ht).1)
    (fun t ht h => (hzt t ht).2 h.le) hZstart
  obtain ⟨hc, hg⟩ := hEnl τ b hτ hb
  have hZerr := hZcmp.trans (mul_le_mul (add_le_add_right hc _) hg (Real.exp_nonneg _)
    (by positivity : 0 ≤ err + η + C))
  have hlast := (hzt b right_mem_uIcc).2 hdistb
  have hvel : ‖Z.v b - V.v b‖ ≤ ‖Z.v b + (∫ t in b..j', force t) - V.v b‖ +
      ‖∫ t in b..j', force t‖ := by
    convert norm_sub_le (Z.v b + (∫ t in b..j', force t) - V.v b) (∫ t in b..j', force t) using 2
    abel
  change ‖Z.x b - V.x b‖ + ‖Z.v b - V.v b‖ ≤ (err + η + C) * G + K * H
  change ‖Z.x b - V.x b‖ + ‖Z.v b + (∫ t in b..j', force t) - V.v b‖ ≤
    (err + η + C) * G at hZerr
  linarith only [hZerr, hlast, hvel]

end
end CoulombR12.Jump
