import CoulombR12.Returns.Visits

/-! Free continuation for negative measuring times. The original time
variable is retained on the graph. Absolute value is used only in an
upper bound for two observations separated by a fixed positive lag. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Negative
open Chart (gap gap_move)
attribute [local irreducible] Force.go
variable {D : ℝ} {H G : Force T} {z w : PhasePoint}

/-- (integral:shear) on the actual initial part of the ATG pulse measure. -/
theorem shear_scale {n : ℕ} (F : GroupSystem n) (i j : Fin n)
    (hr : 0 < F.r i j 0) (ht : t ∈ Icc (-(F.pulseInitialWindow i j D)) 0) :
    |t| * F.qScale i j 0 ≤ F.r i j 0 := by
  have h := F.qScale_pos_of_r_pos hr
  rw [abs_of_nonpos ht.2,← le_div_iff₀ h]
  exact (neg_le.mp ht.1).trans (min_le_right ..)

lemma unshear (m : dist (shear t z).1 (shear t w).1 ≤ p) (v : dist z.2 w.2 ≤ q)
    (r : |t| * q ≤ p) : dist z.1 w.1 ≤ 2*p := by
  have e : z.1-w.1 = ((shear t z).1-(shear t w).1) - t • (z.2-w.2) := by
    simp only [shear,smul_sub]
    abel
  rw [dist_eq_norm,e]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm]
  linarith [(mul_le_mul_of_nonneg_left v (abs_nonneg _)).trans r]

theorem reflection (P : Density T) (H G : Force T) (ht : |t| ≤ T)
    (pp : 0 ≤ p) (qp : 0 ≤ q) (m : dist (shear t z).1 (shear t w).1 ≤ p)
    (v : dist z.2 w.2 ≤ q) (r : |t| * q ≤ p)
    (f : (∫ a in Icc 0 T, ‖H.g a-G.g a‖) ≤ q) :
    dist (H.go P 0 |t| z).1 (G.go P 0 |t| w).1 ≤ (2+2*growth P*(T+1))*p ∧
    dist (H.go P 0 |t| z).2 (G.go P 0 |t| w).2 ≤ 2*(p+q)*growth P := by
  have e := unshear m v r
  have g := growth_pos P
  have l : dist z w ≤ 2*p+q :=
    max_le (e.trans (le_add_of_nonneg_right qp)) (v.trans (le_add_of_nonneg_left (by positivity)))
  have h₀ := left_mem_Icc.mpr ((abs_nonneg _).trans ht)
  have h : |t| ∈ Icc 0 T := ⟨abs_nonneg _,ht⟩
  have vel (a : ℝ) (ha : a ∈ Icc 0 T) : dist (H.go P 0 a z).2 (G.go P 0 a w).2 ≤
      2*(p+q)*growth P := by
    refine (le_max_right ..).trans ((Force.perturbation P H G h₀ ha z w).trans ?_)
    exact mul_le_mul_of_nonneg_right ((add_le_add l f).trans (by linarith)) g.le
  refine ⟨(gap_move P H G (z,w) h₀ h vel).trans ?_,vel _ h⟩
  rw [gap,H.go_self P h₀,G.go_self P h₀,sub_zero,abs_abs]
  refine (add_le_add e (le_refl _)).trans ?_
  have a := add_le_add (mul_le_mul_of_nonneg_left ht pp) r
  rw [mul_comm |t| q] at a
  linarith [mul_le_mul_of_nonneg_left a g.le]

theorem common (P : Density T) (H : Force T) (ht : |t| ≤ T)
    (pp : 0 ≤ p) (qp : 0 ≤ q) (m : dist (shear t z).1 (shear t w).1 ≤ p)
    (v : dist z.2 w.2 ≤ q) (r : |t| * q ≤ p) :
    dist (H.go P 0 |t| z).1 (H.go P 0 |t| w).1 ≤ (2+2*growth P*(T+1))*p ∧
    dist (H.go P 0 |t| z).2 (H.go P 0 |t| w).2 ≤ 2*(p+q)*growth P :=
  reflection P H H ht pp qp m v r (by simpa using qp)

theorem preserve_lag (hs : -D ≤ s) (ht : -D ≤ t) (a : D ≤ d/4) (g : d ≤ |t-s|) :
    d/2 ≤ |(|t|)-(|s|)| := by
  rcases le_total 0 s with h|h <;> rcases le_total 0 t with j|j
  · rw [abs_of_nonneg j,abs_of_nonneg h]
    exact le_trans (by linarith [abs_nonneg (t-s)] : d/2 ≤ |t-s|) le_rfl
  · rw [abs_of_nonpos j,abs_of_nonneg h]
    rw [abs_of_nonpos (by linarith : t-s ≤ 0)] at g
    linarith [neg_le_abs (-t-s)]
  · rw [abs_of_nonneg j,abs_of_nonpos h]
    rw [abs_of_nonneg (by linarith : 0 ≤ t-s)] at g
    linarith [le_abs_self (t- -s)]
  · rw [abs_of_nonpos j,abs_of_nonpos h,neg_sub_neg,abs_sub_comm]
    linarith [abs_nonneg (t-s)]

theorem time_cost (D T : ℝ) (h : D ≤ T) :
    Measure.map (fun t : ℝ => |t|) (volume.restrict (Icc (-D) T)) ≤
      (2:ℝ≥0∞) • times T := by
  refine Measure.le_iff.mpr ?_
  intro U m
  have f : (fun t : ℝ => |t|) ⁻¹' U ∩ Icc (-D) T ⊆
      (U ∩ Icc 0 T) ∪ ((fun s => -s) ⁻¹' (U ∩ Icc 0 T)) := by
    rintro t ⟨a,b⟩
    change |t| ∈ U at a
    rcases le_total 0 t with p|p
    · rw [abs_of_nonneg p] at a
      exact Or.inl ⟨a,p,b.2⟩
    rw [abs_of_nonpos p] at a
    exact Or.inr ⟨a,neg_nonneg.mpr p,by linarith [b.1]⟩
  have u : Measurable (fun t : ℝ => |t|) := measurable_id.abs
  rw [Measure.map_apply u m,Measure.restrict_apply (u m),
    smul_apply,smul_eq_mul,two_mul,times,Measure.restrict_apply m]
  refine (measure_mono f).trans ((measure_union_le ..).trans ?_)
  rw [(Measure.measurePreserving_neg volume).measure_preimage
    (m.inter measurableSet_Icc).nullMeasurableSet]

end Negative

end Returns
end
end CoulombR12
