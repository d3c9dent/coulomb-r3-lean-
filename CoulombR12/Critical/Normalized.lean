import CoulombR12.Critical.Dilation

/-! Continuity of the action of every fixed H¹₀ test on rescaled intervals. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Critical
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Directional
variable {U : ℝ} {Q : Density U} {u : ℝ → R3}
attribute [local irreducible] Density.J m

def normalized (P : Density T) (u : ℝ → R3) (S : ℝ) :=
  kinetic u 1 + S^2 * ∫ t in (0:ℝ)..1, m P (S*t) (path u t)

lemma fit (h : S ∈ Icc 0 T) (j : t ∈ Icc 0 1) : S*t ∈ Icc 0 T :=
  ⟨mul_nonneg h.1 j.1,(mul_le_of_le_one_right h.1 j.2).trans h.2⟩

theorem formula (P : Density T) (h : Trial u S) (sp : 0 < S) (i : S ≤ T) :
    normalized P (dilate S u) S = S*action P u S := by
  have e : (fun t => m P (S*t) (path (dilate S u) t)) =
      (fun t => m P (S*t) (path u (S*t))) := funext fun _ => by rw [primitive]
  rw [normalized,cost u sp (mul_one _),action_eq h.toSquare P sp.le i,e,
    intervalIntegral.integral_comp_mul_left (fun t => m P t (path u t)) sp.ne',
    mul_zero,mul_one,smul_eq_mul]
  field_simp

lemma sign (P : Density T) (sp : 0 < S) (i : S ≤ T) :
    Negative P S ↔ ∃ u : ℝ → R3, Trial u 1 ∧ normalized P u S < 0 := by
  constructor
  · rintro ⟨u,h,e⟩
    exact ⟨_,map h sp (mul_one _),(formula P h sp i).trans_lt (mul_neg_of_pos_of_neg sp e)⟩
  rintro ⟨u,h,e⟩
  have a := map h (inv_pos.mpr sp) (inv_mul_cancel₀ sp.ne')
  have k := formula P a sp i
  rw [show dilate S (dilate S⁻¹ u) = u by simpa using inverse u (inv_pos.mpr sp)] at k
  exact ⟨_,a,neg_of_mul_neg_right (k.symm.trans_lt e) sp.le⟩

theorem continuous (P : Density T) (h : Trial u 1) :
    ContinuousOn (normalized P u) (Icc 0 T) := by
  let c := Density.clip (show (0:ℝ) ≤ 1 by norm_num)
  let g (s t : ℝ) := m P (s*(c t).val) (path u (c t).val)
  have p : Continuous (fun t => path u (c t).val) :=
    (h.toSquare.cont zero_le_one).comp_continuous (Density.clip_cont _).subtypeVal
      (fun t => (c t).property)
  have b : Continuous (fun t => (c t).val) := (Density.clip_cont _).subtypeVal
  have i : ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ) :=
    along P (continuous_fst.mul (b.comp continuous_snd)).continuousOn
      (p.comp continuous_snd).continuousOn (fun y hy => fit hy.1 (c y.2).property)
  have k : ContinuousOn (fun s => ∫ t in (0:ℝ)..1, g s t) (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun s : Icc (0:ℝ) T => g s.val)
      (i.comp_continuous (f:=fun y : Icc (0:ℝ) T × ℝ => (y.1.val,y.2))
        (continuous_fst.subtypeVal.prodMk continuous_snd)
        (fun y => ⟨y.1.property,trivial⟩)) 0 1
  apply (continuousOn_const.add ((continuousOn_id.pow 2).mul k)).congr
  intro s _
  change normalized P u s = kinetic u 1 + s^2 * (∫ t in (0:ℝ)..1, g s t)
  unfold normalized
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  simp only [g,c,Density.clip_eq _ ht]

end
end CoulombR12.Critical
