import CoulombR12.KeplerVolume.Error

/-! Compactness gives one lower radius and a common modulus along each exact orbit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}

lemma compact (K : KeplerSolution) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Icc 0 K.T, 2*ρ ≤ ‖K.z t‖ := by
  obtain ⟨t,h,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr K.hT) K.hz_cont.norm
  exact ⟨‖K.z t‖/2,half_pos (K.hz_pos t h),fun _ g => (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)];exact m g)⟩

lemma accuracy (K : KeplerSolution) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a ∈ Icc 0 K.T, ∀ b ∈ Icc 0 K.T,
      |b-a| < δ → accurate K a b ε := by
  let f : ℝ → PhasePoint := fun t => (K.v t,accel K.N (K.z t))
  have c : ContinuousOn f (Icc 0 K.T) :=
    K.hv_cont.prodMk (K.coulombK_z_cont.const_smul (2/K.N))
  obtain ⟨δ,p,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c) _ ep
  refine ⟨min δ 1,lt_min p one_pos,min_le_right ..,fun a ha b hb d => ?_⟩
  have v (t) (ht : t ∈ uIcc a b) : ‖f a-f t‖ ≤ ε := by
    rw [←dist_eq_norm]
    exact (h _ ha _ (uIcc_subset_Icc ha hb ht)
      ((Real.dist_left_le_of_mem_uIcc ht).trans_lt
        (by rw [Real.dist_eq,abs_sub_comm];exact d.trans_le (min_le_left ..)))).le
  exact ⟨fun t i => (le_max_left ..).trans (v t i),fun t i => (le_max_right ..).trans (v t i)⟩

def time (a h : ℝ) (i : ℕ) := a+i*h

lemma diff (a h : ℝ) (i : ℕ) : time a h (i+1) - time a h i = h := by
  unfold time;push_cast;ring

lemma last (a b : ℝ) (p : 0 < m) : time a ((b-a)/m) m = b := by
  rw [time,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  ring

lemma between (a h : ℝ) (l : i ≤ m) : time a h i ∈ uIcc a (time a h m) := by
  have j : (i:ℝ) ≤ m := by exact_mod_cast l
  rw [mem_uIcc]
  unfold time
  rcases le_total 0 h with x|x
  · exact Or.inl ⟨le_add_of_nonneg_right (by positivity),by gcongr⟩
  exact Or.inr ⟨by linarith only [mul_le_mul_of_nonpos_right j x],
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) x)⟩

end
end CoulombR12.KeplerVolume
