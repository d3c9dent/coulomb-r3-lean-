import CoulombR12.CycleDensity.Free

/-! Keep the full spatial drift radius at a restored bridge and lower only the auxiliary speed floor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume
open Spread (Sample Limited tall fee atom PairBin px qx Bin bin)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {N T a s t c A R H p q u v C d : ℝ}
  {z : PhasePoint} {j : RoughPin} {ρ : RoughPin → ℝ≥0∞} {w : ℝ≥0∞}

lemma bridge_floor (h : Sample N c R T a A) (aa : a ≤ 1) (p : N⁻¹ ≤ boxScaleP0 N d)
    (b : boxScaleP0 N d ≤ 1) :
    ∀ j, bridge N d R a T j ≠ 0 → j.1 ∈ Icc (-a) T ∧ ∃ p q, boxScaleP0 N d ≤ p ∧
      Window N R (fee N T a A R) p q j (bridge N d R a T j) := by
  rintro ⟨t,z⟩ j
  have m : (t,z) ∈ FreePin.box a T (R+4) := by by_contra v; simp [bridge,v] at j
  let U := boxScaleP0 N d
  let p₀ := U + bridgeReach (t,z)
  let q₀ := max ‖z.2‖ (max N⁻¹ ((U + ‖z.1‖)/(R+4)))
  have h₁ : ‖z.1‖ ≤ (1+(R+4))*(R+4) := by
    simpa [FreePin.B,FreePin.ball] using m.2.1
  have h₂ : ‖z.2‖ ≤ R+4 := by simpa [FreePin.ball] using m.2.2
  have r := h.rad
  have np := h.pn
  have u : 0 < U := boxScaleP0_pos h.pn
  have l : min 1 |min t 0| = |min t 0| := by
    have t' : -a ≤ t := m.1.1
    exact min_eq_right (abs_le.mpr ⟨le_min (by linarith) (by norm_num),
      (min_le_right ..).trans zero_le_one⟩)
  have zp := reach_nn (t,z)
  have gp : 0 < p₀ := by unfold p₀; positivity
  have gq : 0 < q₀ := (inv_pos.mpr np).trans_le ((le_max_left ..).trans (le_max_right ..))
  have y : U + ‖z.1‖ ≤ p₀ := add_le_add le_rfl (reach_pos (t,z))
  have pmax : p₀ ≤ tall R := by
    have t₀ : min 1 |min t 0| * ‖z.2‖ ≤ R+4 :=
      (mul_le_of_le_one_left (norm_nonneg _) (min_le_left ..)).trans h₂
    dsimp only [p₀,U,bridgeReach,tall]
    rw [add_max]
    apply max_le <;> nlinarith
  have f : N⁻¹ ≤ N^(-(1/3:ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h.one (by norm_num)
  have qmax : q₀ ≤ tall R := by
    have g := h.height
    refine max_le (h₂.trans g) (max_le ?_ ((div_le_self (by positivity)
      (by linarith : 1 ≤ R+4)).trans (y.trans pmax)))
    exact f.trans ((Real.rpow_le_one_of_one_le_of_nonpos h.one (by norm_num)).trans (by linarith))
  have sm : N^(-3:ℝ) ≤ N⁻¹ := by
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le h.one; norm_num
  have u₀ : U ≤ p₀ := le_add_of_nonneg_right zp
  have w : ‖z.2‖ ≤ q₀ := le_max_left ..
  have k : N⁻¹ ≤ q₀ := (le_max_left ..).trans (le_max_right ..)
  refine ⟨m.1,p₀,q₀,u₀,⟨sm.trans (p.trans u₀),pmax.trans h.fits⟩,
    ⟨sm.trans k,qmax.trans h.fits⟩,pmax,qmax,?_,?_,?_⟩
  · intro tt
    have st : t < 0 := tt
    rw [min_eq_left st.le] at l
    have le := min_eq_right_iff.mp l
    dsimp only [q₀]
    rw [mul_max_of_nonneg _ _ (abs_nonneg _),mul_max_of_nonneg _ _ (abs_nonneg _)]
    refine max_le ?_ (max_le ((mul_le_of_le_one_left (by positivity) le).trans (p.trans u₀))
      ((mul_le_of_le_one_left (by positivity) le).trans
        ((div_le_self (by positivity) (by linarith : 1 ≤ R+4)).trans y)))
    have j : min 1 |min t 0| * ‖z.2‖ ≤ bridgeReach (t,z) := le_max_right ..
    rw [min_eq_left st.le,l] at j
    exact j.trans (le_add_of_nonneg_left u.le)
  · rw [Lag.box_mem]
    exact ⟨((le_add_of_nonneg_left u.le).trans y).trans
      (le_mul_of_one_le_left gp.le (by linarith)),w.trans (le_mul_of_one_le_left gq.le (by linarith))⟩
  rw [bridge,ite_eq_left m]
  have bq : q₀ ≤ bridgeScale N d R z := max_le_max le_rfl (max_le_max f le_rfl)
  have lp := log_pos_of_three_le h.big
  apply ENNReal.ofReal_le_ofReal
  rw [←one_div,mul_assoc]
  refine div_le_div₀ (zero_le_one.trans h.paid) h.paid (by positivity) ?_
  exact (mul_le_mul_of_nonneg_left bq (pow_pos gp 3).le).trans
    (le_mul_of_one_le_left (mul_nonneg (pow_pos gp 3).le (gq.le.trans bq))
      (one_lt_log_of_three_le h.big).le)

lemma bridge_fit (h : Sample N c R T a A) (aa : a ≤ 1) (p : N⁻¹ ≤ boxScaleP0 N d)
    (b : boxScaleP0 N d ≤ 1) :
    Fits N R T a (fee N T a A R) (bridge N d R a T) := by
  intro j m
  obtain ⟨b,p,q,_,e⟩ := bridge_floor h aa p b j m
  exact ⟨b,p,q,e⟩

end
end CoulombR12.CycleDensity
