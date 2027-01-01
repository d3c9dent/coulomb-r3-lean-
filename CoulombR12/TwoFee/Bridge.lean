import CoulombR12.TwoFee.Ordinary

/-! A uniform finite reference mass and the exterior N^(12 d) comparison for any representative in its bridge cube. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoFee
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open TreeVolume Restoration PinMoment
open TwoChords
open TwoChords.Residence (base thick)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n : ℕ} {N c R a T A H s t r u x p q P Q d E μ M α δ : ℝ}
    {z y : PhasePoint} {b j : RoughPin} {w C W : ℝ≥0∞}

/-- The fixed-scale option of eq:bridgealternative, including the signed dates. -/
def bridge (a T E P q : ℝ) : RoughPin → ℝ≥0∞ :=
  (Icc (-a) T ×ˢ Lag.box (E*P) (E*q)).indicator fun _ => unit P q

lemma bridge_m (a T E P q : ℝ) : Measurable (bridge a T E P q) :=
  measurable_const.indicator (measurableSet_Icc.prod Lag.box_m)

lemma bridge_fin (a T E P q : ℝ) (j : RoughPin) : bridge a T E P q j ≠ ⊤ := by
  by_cases m : j ∈ Icc (-a) T ×ˢ Lag.box (E*P) (E*q)
  · rw [bridge,indicator_of_mem m];exact ENNReal.ofReal_ne_top
  rw [bridge,indicator_of_notMem m];exact ENNReal.zero_ne_top

lemma bridge_used (m : bridge a T E P q (t,y) ≠ 0) :
    Test E P q y ∧ bridge a T E P q (t,y) = unit P q := by
  have j : (t,y) ∈ Icc (-a) T ×ˢ Lag.box (E*P) (E*q) := by
    by_contra p;exact m (indicator_of_notMem p _)
  exact ⟨Lag.box_mem.mp j.2,indicator_of_mem j _⟩

lemma bridge_total (ha : 0 ≤ a) (ht : 0 ≤ T) (he : 0 ≤ E) (pp : 0 < P)
    (pq : 0 < q) (qu : q ≤ 1) :
    (∫⁻ j, bridge a T E P q j) ≤
      ENNReal.ofReal ((T+a)*E^6*unitBallVolumeR3^2) := by
  rw [bridge,lintegral_indicator (measurableSet_Icc.prod Lag.box_m),setLIntegral_const,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Lag.box_eq (by positivity)
      (by positivity),unit,Lag.content,sub_neg_eq_add]
  have b := unitBallVolumeR3_nonneg
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((T+a)*E^6*unitBallVolumeR3^2)*q^2 := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ pq.le qu)

lemma bridge_paid (l : Spread.Sample N c R T a A) (v : Bin N z p q)
    (nz : TreeVolume.free N c R a T A (t,castPin t z) ≠ 0)
    (ht : t ∈ Icc (-a) T) (h : ‖y-castPin t z‖ ≤ 2*boxScaleP0 N d)
    (lo : N^(-(1/2:ℝ)-d) ≤ p) (hi : boxScaleP0 N d ≤ q) (dn : 0 ≤ d)
    (e : R+6 ≤ E) :
    TreeVolume.free N c R a T A (t,castPin t z) ≤
      fee N T a A R * ENNReal.ofReal (8*N^(12*d)) *
        bridge a T E (p+boxScaleP0 N d) q (t,y) := by
  obtain ⟨⟨x,u⟩,f⟩ := ordinary l v (le_refl (R+4)) nz
  have pn := l.pn
  have pd : 0 < boxScaleP0 N d := by unfold boxScaleP0;positivity
  have pp := (Real.rpow_pos_of_pos pn _).trans_le lo
  have qp := pd.trans_le hi
  have a₁ : ‖y.1‖ ≤ 2*boxScaleP0 N d + (R+4)*p :=
    (norm_le_norm_sub_add _ _).trans (add_le_add ((norm_fst_le _).trans h) x)
  have a₂ : ‖y.2‖ ≤ 2*boxScaleP0 N d + (R+4)*q :=
    (norm_le_norm_sub_add _ _).trans (add_le_add ((norm_snd_le _).trans h) u)
  have m : (t,y) ∈ Icc (-a) T ×ˢ Lag.box (E*(p+boxScaleP0 N d)) (E*q) :=
    ⟨ht,Lag.box_mem.mpr ⟨by dsimp;nlinarith [l.rad],by dsimp;nlinarith⟩⟩
  rw [bridge,indicator_of_mem m,mul_assoc]
  refine f.trans (mul_le_mul' le_rfl ?_)
  have b : boxScaleP0 N d ≤ N^(4*d)*p := by
    apply le_trans _ (mul_le_mul_of_nonneg_left lo (Real.rpow_pos_of_pos pn (4*d)).le)
    rw [boxScaleP0,←Real.rpow_add pn,←Real.rpow_add pn]
    exact le_of_eq (by congr 1;ring)
  have g : p + boxScaleP0 N d ≤ 2*N^(4*d)*p := by
    linarith [le_mul_of_one_le_left pp.le (Real.one_le_rpow l.one (by positivity : 0 ≤ 4*d))]
  rw [unit,unit,←ENNReal.ofReal_mul (by positivity),←div_eq_mul_inv,←one_div]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (2*N^(4*d)*p)^3*q := by gcongr
    _ = _ := by
      rw [show 12*d = (4*d)*(3:ℕ) by push_cast;ring,Real.rpow_mul_natCast pn.le]
      ring

end
end CoulombR12.TwoFee
