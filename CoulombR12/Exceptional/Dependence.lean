import CoulombR12.Exceptional.Minors

/-! A substitute for the projected ellipticity argument in (exception:ellipt).
Use two free coefficients and one test vector in the output plane. The
right inverse is the actual inverse phase derivative on spatial outputs. -/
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

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {B B' X : R3 →L[ℝ] R3} {f : R3 →L[ℝ] ℝ} {j y j' y' w : R3}
variable {Q : R3 →L[ℝ] PhasePoint}

lemma dependent_in_plane (f : R3 →L[ℝ] ℝ) (Q : R3 →L[ℝ] PhasePoint) (y w : R3) :
    ∃ (e : R3) (a b : ℝ), f e = 0 ∧ (Q e).1 = a • y + b • w ∧
      ¬(e = 0 ∧ a = 0 ∧ b = 0) := by
  let H : (R3 × ℝ × ℝ) →ₗ[ℝ] R3 × ℝ :=
    { toFun := fun x => ((Q x.1).1 - (x.2.1 • y + x.2.2 • w), f x.1)
      map_add' := by
        intro x z
        ext <;> simp [add_smul]
        abel
      map_smul' := by
        intro c x
        simp [smul_add,smul_sub,mul_smul] }
  obtain ⟨⟨e,a,b⟩,h,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := H) (by simp [Module.finrank_prod,R3]))
  change ((Q e).1 - (a • y + b • w), f e) = ((0,0) : R3 × ℝ) at h
  obtain ⟨g,i⟩ := Prod.mk.inj h
  refine ⟨e,a,b,i,sub_eq_zero.mp g,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ne rfl

structure SplitDerivative (X B : R3 →L[ℝ] R3) (Q : R3 →L[ℝ] PhasePoint) (L : ℝ) : Prop where
  nn : 0 ≤ L
  bound : ∀ e, ‖Q e‖ ≤ L * ‖e‖
  identity : ∀ e, X (Q e).1 + B (Q e).2 = e

/-- Two independent directions cannot both be lost by the projected
position map when the projected velocity block is small. -/
theorem approximate_dependence (h : SplitDerivative X B Q L) (fj : f j = ‖j‖)
    (pj : δ ≤ ‖j‖) (dp : 0 < δ)
    (hb : ∀ x, ‖minor f j (B x)‖ ≤ r * ‖x‖) (rn : 0 ≤ r)
    (small : 2*r*L ≤ δ)
    (hy : ‖minor f j (X y)‖ ≤ A) (hw : ‖minor f j (X w)‖ ≤ A) :
    ∃ a b : ℝ, 0 < |a| + |b| ∧
      ‖a • y + b • w‖ ≤ (2*L*A/δ) * (|a| + |b|) := by
  obtain ⟨e,a,b,fe,eq,ne⟩ := dependent_in_plane f Q y w
  have e₁ : ‖minor f j (X (Q e).1)‖ ≤ A * (|a| + |b|) := by
    rw [eq,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _))).trans_eq (by ring)
  have e₂ : ‖minor f j (B (Q e).2)‖ ≤ r * (L*‖e‖) :=
    (hb _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (h.bound _)) rn)
  have e₃ : δ*‖e‖ ≤ A * (|a| + |b|) + r * (L*‖e‖) := by
    refine (minor_small fj pj fe).trans ?_
    have eq' := congrArg (minor f j) (h.identity e)
    rw [map_add] at eq'
    rw [←eq']
    exact (norm_add_le ..).trans (add_le_add e₁ e₂)
  have e₄ : δ*‖e‖ ≤ 2*(A * (|a| + |b|)) := by
    linarith only [e₃,mul_le_mul_of_nonneg_right small (norm_nonneg e)]
  refine ⟨a,b,?_,?_⟩
  · by_contra! q
    have za : |a| = 0 := by linarith [abs_nonneg a,abs_nonneg b]
    have zb : |b| = 0 := by linarith [abs_nonneg a,abs_nonneg b]
    rw [za,zb,add_zero,mul_zero,mul_zero] at e₄
    exact ne ⟨norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right e₄ dp),abs_eq_zero.mp za,abs_eq_zero.mp zb⟩
  rw [←eq,div_mul_eq_mul_div,le_div_iff₀ dp]
  refine (mul_le_mul_of_nonneg_right ((norm_fst_le _).trans (h.bound _)) dp.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left e₄ h.nn]

lemma near_line {M : ℝ} (hy : ‖y‖ ≤ M) (hw : r ≤ ‖w‖) (rp : 0 < r) (ru : r ≤ 1)
    (hn : 0 ≤ η) (small : 2*η ≤ r)
    (rel : ∃ a b : ℝ, 0 < |a| + |b| ∧ ‖a • y + b • w‖ ≤ η * (|a| + |b|)) :
    ∃ t : ℝ, ‖y + t • w‖ ≤ 2*(1+M)*η/r := by
  obtain ⟨a,b,p,e⟩ := rel
  have g : |b| *r ≤ η*(|a|+|b|) + |a| *M := by
    have w₁ : |b| *r ≤ ‖b • w‖ := by
      rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    have y₁ : ‖a • y‖ ≤ |a| *M := by
      rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    rw [add_comm] at e
    exact w₁.trans ((sub_le_iff_le_add.mp (norm_sub_le_norm_add _ _)).trans (add_le_add e y₁))
  have k : (|a|+|b|)*r ≤ 2*(1+M)*|a| := by
    linarith only [g,mul_le_mul_of_nonneg_right small p.le,mul_le_mul_of_nonneg_left ru (abs_nonneg a)]
  have ap : a ≠ 0 := by
    rintro rfl
    rw [abs_zero,mul_zero] at k
    exact (mul_pos p rp).not_ge k
  refine ⟨b/a,?_⟩
  apply le_of_mul_le_mul_left _ (abs_pos.mpr ap)
  rw [←Real.norm_eq_abs,←norm_smul,smul_add,smul_smul,mul_div_cancel₀ _ ap,
    Real.norm_eq_abs,←mul_div_assoc,le_div_iff₀ rp]
  refine (mul_le_mul_of_nonneg_right e rp.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left k hn]

end Exceptional
end
end CoulombR12
