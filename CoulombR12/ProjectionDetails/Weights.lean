import CoulombR3.Section2.RankProjection

/-! Retain the actual zero-extended projection factors and both inequalities in the conditional-entropy estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ProjectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
set_option synthInstance.maxSize 8192

theorem weighted
    {I J H : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H]
    (X : I → Type*) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (S : J → Finset I) (p m q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcover : ∀ i : I, (Finset.univ.filter (fun j : J => i ∈ S j)).card = p)
    (encode : H ↪ ((i : I) → X i))
    (Valid : ∀ j, ((i : S j) → X i.1) → Prop)
    (Y : J → Type*) [∀ j, Fintype (Y j)]
    (project : ∀ j, {y // Valid j y} → Y j)
    (size weight : ∀ j, Y j → ℝ)
    (hsize : ∀ j y, 0 ≤ size j y) (hw : ∀ j y, 0 ≤ weight j y)
    (W : H → ℝ) (hW : ∀ h, 0 ≤ W h)
    {A D lam : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D) (hlam : 0 ≤ lam)
    (hfiber : ∀ j z,
      (Nat.card {y // project j y = z} : ℝ) ≤ A * (1 + size j z) ^ m)
    (hcut : 1 / (q * D) ≤ lam ∨ ∀ j z, D < size j z → weight j z = 0)
    (hvalid : ∀ (h : H) (j : J), Valid j (fun i => encode h i.1))
    (hpoint : ∀ h,
      W h ^ p ≤ ∏ j, (let z := project j ⟨(fun i => encode h i.1), hvalid h j⟩
                    Real.exp (-lam * size j z) * weight j z)) :
    let C := A * (Real.exp 1 * (m.factorial : ℝ) * (q : ℝ) ^ m) * (2 + D) ^ m
    ∃ F : ∀ j, ((i : S j) → X i.1) → ℝ,
      F = (fun j y =>
        if hy : Valid j y then
          Real.exp (-lam * size j (project j ⟨y, hy⟩)) * weight j (project j ⟨y, hy⟩)
        else 0) ∧
      (∀ j y, 0 ≤ F j y) ∧
      (∀ j, (∑ y, F j y) ≤ C * ∑ z, weight j z) ∧
      (∑ h, W h) ^ p ≤ ∏ j, ∑ y, F j y ∧
      (∏ j, ∑ y, F j y) ≤ C ^ Fintype.card J * ∏ j, ∑ z, weight j z := by
  dsimp only
  classical
  let F : ∀ j, ((i : S j) → X i.1) → ℝ := fun j y =>
    if hy : Valid j y then
      Real.exp (-lam * size j (project j ⟨y, hy⟩)) * weight j (project j ⟨y, hy⟩)
    else 0
  have hF : ∀ j y, 0 ≤ F j y := by
    intro j y
    dsimp [F]
    split
    · exact mul_nonneg (Real.exp_pos _).le (hw _ _)
    · exact le_rfl
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hper : ∀ h, W h ≤ ∏ j, (F j (fun i => encode h i.1)) ^ (1 / (p : ℝ)) := by
    intro h
    rw [← finset_prod_rpow_nonneg _ _ (fun j _ => hF j _) _]
    have hprod : W h ^ p ≤ ∏ j, F j (fun i => encode h i.1) := by
      simpa [F, hvalid] using hpoint h
    have hpow := Real.rpow_le_rpow (pow_nonneg (hW h) _) hprod (by positivity : 0 ≤ 1 / (p : ℝ))
    rw [← Real.rpow_natCast, one_div, Real.rpow_rpow_inv (hW h) hpR.ne'] at hpow
    simpa only [one_div] using hpow
  let productWeight := fun x : (i : I) → X i =>
    ∏ j, (F j (fun i => x i.1)) ^ (1 / (p : ℝ))
  have hsub : (∑ h, productWeight (encode h)) ≤ ∑ x, productWeight x := by
    rw [← Finset.sum_image encode.injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hF j _) _)
  have hsum (j : J) :
      (∑ y, F j y) ≤
        (A * (Real.exp 1 * (m.factorial : ℝ) * (q : ℝ) ^ m) * (2 + D) ^ m) *
          ∑ z, weight j z := by
    simp only [F, Finset.sum_dite, Finset.sum_const_zero, add_zero]
    let Yvalid := (Finset.univ : Finset ((i : S j) → X i.1)).filter (Valid j)
    let e : Yvalid ≃ {y // Valid j y} :=
      Equiv.subtypeEquivRight fun y => by simp [Yvalid]
    let f : {y // Valid j y} → ℝ := fun y =>
      Real.exp (-lam * size j (project j y)) * weight j (project j y)
    change (∑ y : Yvalid, f (e y)) ≤ _
    rw [Fintype.sum_equiv e (fun y => f (e y)) f (fun _ => rfl)]
    exact sum_projection_fibers_le (project j) (size j) (weight j) (hsize j) (hw j)
        m q hq hA hD hlam (hfiber j) (by
          rcases hcut with h | h
          · exact Or.inl h
          · exact Or.inr (h j))
  refine ⟨F, rfl, hF, hsum, ?_, ?_⟩
  · have t : (∑ h, W h) ≤ ∏ j, (∑ y, F j y) ^ (1 / (p : ℝ)) := by
      calc
        (∑ h, W h) ≤ ∑ h, productWeight (encode h) := Finset.sum_le_sum fun h _ => hper h
        _ ≤ ∑ x, productWeight x := hsub
        _ ≤ ∏ j, (∑ y, F j y) ^ (1 / (p : ℝ)) :=
          loomis_whitney_projection X S p hp hcover F hF
    have hnn (j : J) : 0 ≤ ∑ y, F j y := Finset.sum_nonneg fun _ _ => hF _ _
    rw [← finset_prod_rpow_nonneg _ _ (fun j _ => hnn j) _] at t
    have u := pow_le_pow_left₀ (Finset.sum_nonneg (fun h _ => hW h)) t p
    have hn := Finset.prod_nonneg (s := Finset.univ) (fun j _ => hnn j)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn,
      one_div, inv_mul_cancel₀ hpR.ne', Real.rpow_one, Real.rpow_natCast] at u
    exact u
  · rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact real_prod_le_prod _ _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => hF _ _)
      (fun j _ => hsum j)

end
end CoulombR12.ProjectionDetails
