import CoulombR12.Exceptional.Targets

/-! Target verification. The perturbation of the velocity equation is
measured in integrated form. In particular a bounded correction of the
physical velocity is charged only at the two ends of a subinterval. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Application
variable {D b : ℝ} {Z : Curve} {Y : ℝ → PhasePoint} {I : Set ℝ} {z : PhasePoint}
    {m n k : ℕ}
attribute [local irreducible] Density.move


def accel (P : Density T) (Y : ℝ → PhasePoint) (t : ℝ) :=
  selfField P.f t (Y t).1

structure Defect (P : Density T) (Y : ℝ → PhasePoint) (I : Set ℝ) (A : ℝ) : Prop where
  cont : ContinuousOn Y I
  pos : ∀ s ∈ I, ∀ t ∈ I, (Y t).1 - (Y s).1 = ∫ r in s..t, (Y r).2
  vel : ∀ s ∈ I, ∀ t ∈ I, ‖(Y t).2 - (Y s).2 - ∫ r in s..t, accel P Y r‖ ≤ A

lemma ca (P : Density T) (cy : ContinuousOn Y I) (h : I ⊆ Icc 0 T) :
    ContinuousOn (accel P Y) I :=
  by
  have m : MapsTo (fun r => (r,(Y r).1)) I (Icc 0 T ×ˢ (univ : Set R3)) :=
    fun _ ht => ⟨h ht,trivial⟩
  have x := P.ce.comp (continuousOn_id.prodMk cy.fst) m
  unfold accel; simpa only [Function.comp_def,Function.uncurry,id_eq] using x

lemma field (P : Density T) (ht : t ∈ Icc 0 T) (x y : R3) :
    ‖selfField P.f t x - selfField P.f t y‖ ≤ P.M * ‖x-y‖ := by
  simpa only [Window.canonical,RoughFieldData.extend,ite_eq_left ht] using
    (Window.canonical P).value_lipschitz t x y

/-- On a closed piece free of large forces the phase agrees with the
unforced characteristic through the left endpoint up to A times the
usual stability constant. No derivative of the correction is used. -/
theorem compare (ht : Icc a b ⊆ Icc 0 T) (ha : 0 ≤ A)
    (h : Defect P Y (Icc a b) A) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖Y u - P.move s u (Y s)‖ ≤ A * growth P := by
  let X := fun u => P.move s u (Y s)
  let K := max 1 P.M
  have kn : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  have cx : ContinuousOn X (Icc a b) := (P.curve_cont s (Y s)).continuousOn
  have cy := h.cont
  have c := (cy.sub cx).norm
  have bound : |u-s| ≤ T := abs_le.mpr
    ⟨by linarith [(ht hu).1,(ht hs).2],by linarith [(ht hu).2,(ht hs).1]⟩
  refine le_trans (b:=A * Real.exp (K*|u-s|)) ?_
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left bound kn)) ha)
  refine rough_gronwall_unordered hs kn ha c ?_ u hu
  intro t tt
  have i := uIcc_subset_Icc hs tt
  have j := uIoc_subset_uIcc.trans i
  have cost : IntegrableOn (fun r => K * ‖Y r - X r‖) (uIoc s t) :=
    ((continuousOn_const.mul c).integrableOn_Icc).mono_set j
  have est (f g : ℝ → R3) (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
      (e : ∀ r ∈ Icc a b, ‖f r - g r‖ ≤ K * ‖Y r - X r‖) :
      ‖(∫ r in s..t, f r) - ∫ r in s..t, g r‖ ≤ ∫ r in uIoc s t, K * ‖Y r-X r‖ := by
    have hf := (cf.mono i).intervalIntegrable (μ:=volume)
    have hg := (cg.mono i).intervalIntegrable (μ:=volume)
    rw [←intervalIntegral.integral_sub hf hg]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_on (hf.sub hg).norm.def' cost measurableSet_uIoc
        fun r hr => e r (j hr))
  have init : X s = Y s := P.move_self (ht hs) (Y s)
  have ep : (X t).1 - (Y s).1 = ∫ r in s..t, (X r).2 := by
    rw [← show (X s).1 = (Y s).1 from congrArg Prod.fst init]
    exact P.pos_step (ht hs) (ht hs) (ht tt) _
  have ev : (X t).2 - (Y s).2 = ∫ r in s..t, accel P X r := by
    rw [← show (X s).2 = (Y s).2 from congrArg Prod.snd init]
    exact P.vel_step (ht hs) (ht hs) (ht tt) _
  change ‖Y t-X t‖ ≤ A + ∫ r in uIoc s t, K * ‖Y r - X r‖
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  refine max_le ?_ ?_
  · rw [←sub_sub_sub_cancel_right (Y t).1 (X t).1 (Y s).1,h.pos s hs t tt,ep]
    refine (est _ _ cy.snd cx.snd ?_).trans (le_add_of_nonneg_left ha)
    intro r _
    exact (le_max_right ‖(Y r).1-(X r).1‖ ‖(Y r).2-(X r).2‖).trans
      (le_mul_of_one_le_left (norm_nonneg (Y r-X r)) (le_max_left ..))
  · have eq : (Y t).2 - (X t).2 =
        ((Y t).2 - (Y s).2 - ∫ r in s..t, accel P Y r) +
          ((∫ r in s..t, accel P Y r) - ∫ r in s..t, accel P X r) := by
      rw [← ev]; abel
    rw [eq]
    refine (norm_add_le ..).trans (add_le_add (h.vel s hs t tt)
      (est _ _ (ca P cy ht) (ca P cx ht) ?_))
    intro r hr
    apply (field P (ht hr) _ _).trans
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    exact mul_le_mul (le_max_right ..) (le_max_left _ _) (norm_nonneg _) kn

end Application

end Exceptional
end
end CoulombR12
