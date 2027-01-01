import CoulombR12.AnchorFlight.Pair

/-! The R3 smooth-flight argument adapted to the physical equations and primitive bound alone, with no R3 stopping rule. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

open VelocityTest Restoration
variable {U : RoughSpatialField} {i₀ : Fin n} {t₁ : ℝ}

lemma difference (u : BoundOnInterval B P i₀ W) (h : Restore.Actual B.toVlasovBackground P)
    (hs : s ∈ Icc 0 P.t₁) (ht : t₁ ∈ Icc 0 P.t₁) :
    ‖P.v i₀ t₁ - P.v i₀ s - (∫ r in s..t₁, fieldAtOnInterval B P i₀ r)‖ ≤ 2 * W := by
  have p := h.ph
  have e := h.stop
  have a := (norm_sub_le ..).trans (add_le_add (u _ ht) (u _ hs))
  have it := fcOnInterval p e i₀
  rw [←intervalIntegral.integral_interval_sub_left
    (it.mono (uIcc_subset_Icc ⟨le_rfl,p.nn⟩ ht)).intervalIntegrable
    (it.mono (uIcc_subset_Icc ⟨le_rfl,p.nn⟩ hs)).intervalIntegrable,two_mul]
  unfold unpaidOnInterval at a
  convert a using 2
  abel

variable (Y₀ : RoughLeg (Kick.spanOnInterval B) U.value 0)
lemma adjusted (u : BoundOnInterval B P i₀ W) (x : Restore.Actual B.toVlasovBackground P)
    (hs : s ∈ Icc 0 P.t₁) (ht : t₁ ∈ Icc 0 P.t₁) :
    ‖(P.v i₀ t₁-Y₀.v t₁) - (P.v i₀ s-Y₀.v s) - ∫ r in s..t₁, gapFOnInterval P i₀ Y₀ r‖ ≤
      2 * W := by
  have fit := x.stop
  have sub := to_spanOnInterval fit
  have b := Y₀.field_integrable _ (sub hs) _ (sub ht)
  have d := (fcOnInterval (x.ph) fit i₀).mono (uIcc_subset_Icc hs ht)
  have eq := Y₀.v_equation _ (sub hs) _ (sub ht)
  simp only [Pi.zero_apply,add_zero] at eq
  unfold gapFOnInterval
  rw [intervalIntegral.integral_sub d.intervalIntegrable b]
  convert difference u x hs ht using 2
  rw [sub_sub_sub_comm (P.v _ _),eq]
  abel

lemma advance_from (a : Kick.FieldOnInterval B U) (u : BoundOnInterval B P i₀ W) (x : Restore.Actual B.toVlasovBackground P)
    (hs : s ∈ Icc 0 P.t₁) (ht : t₁ ∈ Icc 0 P.t₁) :
    Kick.deltaOnInterval P i₀ Y₀ t₁ ≤ Real.exp (Restoration.rateOnInterval B * |t₁-s|) *
      (Kick.deltaOnInterval P i₀ Y₀ s + 2*W) := by
  have fit := x.stop
  have sub := to_spanOnInterval fit
  have c := x.ph
  have vx : ContinuousOn (P.v i₀) (Icc 0 P.t₁) := by rw [←c.zero]; exact P.hv_cont _
  have vy := Y₀.continuous_v.mono sub
  have ec : ContinuousOn (Kick.deltaOnInterval P i₀ Y₀) (Icc 0 P.t₁) :=
    ((one_x c i₀).sub (Y₀.continuous_x.mono sub)).norm.add (vx.sub vy).norm
  rw [mul_comm]
  refine rough_gronwall_unordered hs (rate_nnOnInterval B)
    (add_nonneg (delta_nnOnInterval ..) (mul_nonneg (by norm_num) (u.nonnegOnInterval c))) ec ?_ _ ht
  intro t h
  have arc := (uIoc_subset_uIcc (a:=s) (b:=t)).trans (uIcc_subset_Icc hs h)
  have g : IntervalIntegrable (gapFOnInterval P i₀ Y₀) volume s t :=
    ((fcOnInterval c fit i₀).mono (uIcc_subset_Icc hs h)).intervalIntegrable.sub
      (Y₀.field_integrable _ (sub hs) _ (sub h))
  have j := intervalIntegrable_iff.mp g.norm
  have k := ((vx.sub vy).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have v := (ec.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  simp only [Pi.sub_apply] at k
  have b : (∫ r in Set.uIoc s t, ‖P.v i₀ r - Y₀.v r‖) + (∫ r in Set.uIoc s t, ‖gapFOnInterval P i₀ Y₀ r‖) ≤
      ∫ r in Set.uIoc s t, Restoration.rateOnInterval B * Kick.deltaOnInterval P i₀ Y₀ r := by
    rw [←integral_add k j]
    apply setIntegral_mono_on (k.add j) (v.const_mul _) measurableSet_uIoc
    intro r hr
    have z := arc hr
    have l : ‖gapFOnInterval P i₀ Y₀ r‖ ≤ B.L0*‖P.x i₀ r-Y₀.x r‖ := by
      rw [gapFOnInterval,a.pos _ ⟨z.1,z.2.trans fit⟩]
      exact B.hE_lip_global _ _ _
    simp only [Pi.add_apply,Kick.deltaOnInterval,Restoration.rateOnInterval]
    linarith only [l,norm_nonneg (P.x i₀ r-Y₀.x r),mul_nonneg B.hL0 (norm_nonneg (P.v i₀ r-Y₀.v r))]
  have d := diff_increment vx vy hs h
    (P.hx_int i₀ s (c.zero.symm ▸ hs) t (c.zero.symm ▸ h))
    (Y₀.x_equation _ (sub hs) _ (sub h))
  have e := adjusted Y₀ u x hs h
  have r := (norm_le_norm_sub_add ..).trans (add_le_add e
    intervalIntegral.norm_integral_le_integral_norm_uIoc)
  unfold Kick.deltaOnInterval at *
  linarith only [d,r,b,norm_le_norm_sub_add (P.v i₀ t-Y₀.v t) (P.v i₀ s-Y₀.v s)]

lemma advanced (a : Kick.FieldOnInterval B U) (u : BoundOnInterval B P i₀ W) (x : Restore.Actual B.toVlasovBackground P)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    Kick.deltaOnInterval P i₀ Y₀ t ≤ ampOnInterval B * (Kick.deltaOnInterval P i₀ Y₀ s + 2*W) := by
  have h := (x.stop).trans B.hT_le_one
  have l : |t-s| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [ht.2,hs.1],by linarith [hs.2,ht.1]⟩
  refine (advance_from Y₀ a u x hs ht).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right (rate_nnOnInterval B) l)) ?_)
  exact add_nonneg (delta_nnOnInterval ..) (by have := u.nonnegOnInterval (x.ph); positivity)

lemma smooth (z : PhasePoint) (fld : Kick.FieldOnInterval B U) (u : BoundOnInterval B P i₀ W)
    (pr : Restore.Actual B.toVlasovBackground P) (hs : s ∈ Icc (-B.Tbar) P.t₁) (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖Lag.moveOnInterval B U t z-actual P i₀ t‖ ≤
      8*ampOnInterval B * (‖Lag.moveOnInterval B U s z-actual P i₀ s‖+W) := by
  let X : RoughLeg (Kick.spanOnInterval B) U.value 0 :=
    RoughLeg.ofSpatialFlow U (Kick.zeroOnInterval B) integrableOn_zero z
  have ph := pr.ph
  have f := pr.stop
  have a : pin s ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le hs.2 ph.nn⟩
  have b : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 ph.nn⟩
  have j : s ∈ Kick.spanOnInterval B := ⟨hs.1,hs.2.trans f⟩
  have k : t ∈ Kick.spanOnInterval B := ⟨ht.1,ht.2.trans f⟩
  have l : -1 ≤ s := by linarith [hs.1,B.hTbar_le,B.hT_le_one]
  have m : -1 ≤ t := by linarith [ht.1,B.hTbar_le,B.hT_le_one]
  rw [Lag.move_atOnInterval j,Lag.move_atOnInterval k,norm_sub_rev,norm_sub_rev _ (actual P i₀ s)]
  change ‖actual P i₀ t-Kick.pathOnInterval X t‖ ≤ 8*ampOnInterval B*(‖actual P i₀ s-Kick.pathOnInterval X s‖ + W)
  rw [VelocityTest.free_legOnInterval X fld j,VelocityTest.free_legOnInterval X fld k,actual,actual,←cast_sub]
  have d₁ := shear_gap s (history P (pin s) i₀) (Kick.pathOnInterval X (pin s)) l
  have d₂ : ‖history P (pin t) i₀-Kick.pathOnInterval X (pin t)‖ ≤ Kick.deltaOnInterval P i₀ X (pin t) :=
    max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have e := le_trans d₂ (advanced X fld u pr a b)
  have d₃ : Kick.deltaOnInterval P i₀ X (pin s) ≤
      2*‖history P (pin s) i₀-Kick.pathOnInterval X (pin s)‖ := by
    rw [two_mul]
    exact add_le_add (norm_fst_le (history P (pin s) i₀-Kick.pathOnInterval X (pin s))) (norm_snd_le (history P (pin s) i₀-Kick.pathOnInterval X (pin s)))
  refine (cast_one m _).trans ((mul_le_mul_of_nonneg_left e (by norm_num)).trans ?_)
  have d₄ := d₃.trans (mul_le_mul_of_nonneg_left d₁ (by norm_num))
  have wn := u.nonnegOnInterval ph
  linarith only [mul_le_mul_of_nonneg_left d₄ (amp_posOnInterval B).le,mul_nonneg (amp_posOnInterval B).le wn]

end
end CoulombR12.AnchorFlight
