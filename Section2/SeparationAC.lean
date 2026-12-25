import CoulombR3.Section2.BeforeTerminal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
open MeasureTheory Set Filter
open scoped Interval
namespace CoulombR3.Section2
open CoulombR3.Section1
theorem lemma_2_1_separation_interior
    {Tbar T : ℝ} (hTbar : 0 < Tbar) (hTbar_le : Tbar ≤ T) (_hT1 : T ≤ 1)
    {D0 : ℝ → ℝ} (hD0_nn : ∀ t, 0 ≤ D0 t) (hD0_zero : ∀ t < 0, D0 t = 0)
    (hD0_int : IntegrableOn D0 (Icc (0 : ℝ) T) volume)
    (hfield : ∫ t in Icc (0 : ℝ) T, (t + Tbar) * D0 t ≤ 1 / 16)
    {a b : ℝ} (ha : a ∈ Icc (-Tbar) T) (hb : b ∈ Icc (-Tbar) T)
    {y y' y'' : ℝ → R3} {v : R3}

    (hc : ContinuousOn y (uIcc a b))
    (hy : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt y (y' t) t)
    (hac : AbsolutelyContinuousOnInterval y' a b)
    (hya : y a = 0) (hy'a : y' a = v)
    (hacc : ∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt y' (y'' t) t ∧
      ‖y'' t‖ ≤ D0 t * ‖y t‖) :
    ‖y b - (b - a) • v‖ ≤ |b - a| * ‖v‖ / 15 := by
  let L : R3 ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let p : Fin 3 → R3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have coord (i : Fin 3) := (p i).lipschitzWith.comp_absolutelyContinuousOnInterval hac
  have eq (t) (ht : t ∈ uIcc a b) (i : Fin 3) :
      deriv (p i ∘ y') =ᵐ[volume.restrict (Ι a t)] (fun u => p i (y'' u)) := by
    have H := ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIcc.trans (uIcc_subset_uIcc left_mem_uIcc ht)) hacc
    filter_upwards [H] with r hr
    exact ((p i).hasFDerivAt.comp_hasDerivAt r hr.1).deriv
  have hi (t) (ht : t ∈ uIcc a b) : IntervalIntegrable y'' volume a t := by
    rw [intervalIntegrable_iff,IntegrableOn,← L.integrable_comp_iff,integrable_pi_iff]
    intro i
    exact intervalIntegrable_iff.mp (((coord i).mono (uIcc_subset_uIcc left_mem_uIcc ht)).intervalIntegrable_deriv.congr_ae (eq t ht i))
  refine lemma_2_1_separation_ae hTbar hTbar_le _hT1 hD0_nn hD0_zero hD0_int hfield ha hb
    hc hac.continuousOn
    (hi b right_mem_uIcc) hya hy'a ?_ ?_ (hacc.mono fun _ h => h.2)
  · intro t ht
    have sub := uIcc_subset_uIcc left_mem_uIcc ht
    have bounds := Set.Icc_subset_Icc_iff (show min a t ≤ max a t from min_le_max) |>.mp
      (show Icc (min a t) (max a t) ⊆ Icc (min a b) (max a b) from sub)
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right (hc.mono sub)
      (fun r hr => (hy r (Ioo_subset_Ioo bounds.1 bounds.2 hr)).hasDerivWithinAt)
      (hac.continuousOn.mono sub).intervalIntegrable).symm
  intro t ht
  apply L.injective
  funext i
  change p i (y' t-y' a) = p i (∫ u in a..t, y'' u)
  rw [map_sub,← (p i).intervalIntegral_comp_comm (hi t ht),
    ← intervalIntegral.integral_congr_ae_restrict (eq t ht i)]
  exact ((coord i).mono (uIcc_subset_uIcc left_mem_uIcc ht)).integral_deriv_eq_sub.symm

theorem lemma_2_1_separation_ac
    {Tbar T : ℝ} (hTbar : 0 < Tbar) (hTbar_le : Tbar ≤ T) (_hT1 : T ≤ 1)
    {D0 : ℝ → ℝ} (hD0_nn : ∀ t, 0 ≤ D0 t) (hD0_zero : ∀ t < 0, D0 t = 0)
    (hD0_int : IntegrableOn D0 (Icc (0 : ℝ) T) volume)
    (hfield : ∫ t in Icc (0 : ℝ) T, (t + Tbar) * D0 t ≤ 1 / 16)
    {a b : ℝ} (ha : a ∈ Icc (-Tbar) T) (hb : b ∈ Icc (-Tbar) T)
    {y y' y'' : ℝ → R3} {v : R3}

    (hy : ∀ t ∈ uIcc a b, HasDerivAt y (y' t) t)
    (hac : AbsolutelyContinuousOnInterval y' a b)
    (hya : y a = 0) (hy'a : y' a = v)
    (hacc : ∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt y' (y'' t) t ∧
      ‖y'' t‖ ≤ D0 t * ‖y t‖) :
    ‖y b - (b - a) • v‖ ≤ |b - a| * ‖v‖ / 15 := by
  exact lemma_2_1_separation_interior hTbar hTbar_le _hT1 hD0_nn hD0_zero hD0_int hfield
    ha hb (fun t ht => (hy t ht).continuousAt.continuousWithinAt)
    (fun t ht => hy t (Ioo_subset_Icc_self ht)) hac hya hy'a hacc
end CoulombR3.Section2
