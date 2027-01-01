import CoulombR12.MinorDetails.Absorb

/-! The mesh constant is chosen independently of the model, the slice and p. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MinorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace
open Exceptional
open Exceptional.Rank (remainder mono cell grid cell_mem cell_dist card_grid)
open SharpMinor (Model)
variable {T R M p c₁ c₂ η U A D W ε x y r s a t b k : ℝ}
  {F G j₀ y₀ : ℝ × ℝ → R3} {f g : R3 →L[ℝ] ℝ} {E : Set (ℝ × ℝ)} {j v : R3}
set_option synthInstance.maxSize 8192

structure Ready (M c₁ c₂ η p : ℝ) : Prop where
  mn : 0 ≤ M
  cp : 0 < c₁
  cp' : 0 < c₂
  ep : 0 < η
  eu : η ≤ 1
  pp : 0 < p
  pu : p ≤ 1
  sm : 12*M*η ≤ c₂
  decay : p^(0.45:ℝ) ≤ η*p^(0.001:ℝ)
  mesh : p^(0.433:ℝ) ≤ η*p^(0.001:ℝ)
  small : 16*M^2*slope M c₂ p ≤ c₁*p^(0.431:ℝ)

lemma setup (mn : 0 ≤ M) (cp : 0 < c₁) (cp' : 0 < c₂) :
    ∃ η, 0 < η ∧ ∀ᶠ p in 𝓝[>] (0 : ℝ), Ready M c₁ c₂ η p := by
  let η := min 1 (c₂/(12*M+1))
  have ep : 0 < η := by unfold η;positivity
  have sm : 12*M*η ≤ c₂ := (mul_le_mul_of_nonneg_right
    (show 12*M ≤ 12*M+1 by linarith) ep.le).trans
    ((le_div_iff₀' (by positivity : 0 < 12*M+1)).mp (min_le_right ..))
  have k := scale_small (by norm_num : (0.001:ℝ) < 0.433) 1 ep
  have i := scale_small (by norm_num : (0.431:ℝ) < 0.432)
    (16*M^2*width M c₂) (half_pos cp)
  have j := scale_small (by norm_num : (0.431:ℝ) < 0.45) (16*M^2) (half_pos cp)
  refine ⟨η,ep,?_⟩
  filter_upwards [k,i,j,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with p a b c h l
  have pp : 0 < p := h
  have pu := (show p < 1 from l).le
  rw [one_mul] at a
  refine ⟨mn,cp,cp',ep,min_le_left ..,pp,pu,sm,
    (mono pp pu (by norm_num : (0.433:ℝ) ≤ 0.45)).trans a.le,a.le,?_⟩
  unfold slope
  linarith only [b,c]

lemma Ready.first (h : Ready M c₁ c₂ η p) :
    0 < η*p^(0.001:ℝ) ∧ η*p^(0.001:ℝ) ≤ 1 :=
  ⟨mul_pos h.ep (Real.rpow_pos_of_pos h.pp _),(mul_le_mul h.eu
    (Real.rpow_le_one h.pp.le h.pu (by norm_num)) (Real.rpow_nonneg h.pp.le _) zero_le_one).trans_eq
    (one_mul _)⟩

lemma Ready.second (h : Ready M c₁ c₂ η p) :
    0 < p^(0.433:ℝ) ∧ p^(0.433:ℝ) ≤ 1 :=
  ⟨Real.rpow_pos_of_pos h.pp _,Real.rpow_le_one h.pp.le h.pu (by norm_num)⟩

end
end CoulombR12.MinorDetails
