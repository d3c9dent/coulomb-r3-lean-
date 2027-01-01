import CoulombR12.ContactTube.Mesh

/-! Use the length integral of the prescribed curve. No pointwise speed bound on that curve is required. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ContactTube
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
open BlockVolume (Index date select)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Γ : ℝ → R3}
    {Y : ℝ → Ω → R3} {a T b C c M L R s t : ℝ} {F : FlowData a T}

def length (Γ : ℝ → R3) (t : ℝ) := ∫ s in (0:ℝ)..t, ‖deriv Γ s‖

def cost (Γ : ℝ → R3) (M t : ℝ) := M*t + length Γ t

lemma increment (ac : AbsolutelyContinuousOnInterval Γ 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (deriv Γ) volume s t ∧ Γ t - Γ s = ∫ r in s..t, deriv Γ r := by
  have d := ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  refine Detail.velocity_increment ac ?_ (Icc_subset_uIcc hs) (Icc_subset_uIcc ht)
  filter_upwards [ae_restrict_of_ae d,ae_restrict_mem measurableSet_uIcc] with r h m
  exact (h m).hasDerivAt

lemma segment (ac : AbsolutelyContinuousOnInterval Γ 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (l : s ≤ t) :
    ‖Γ t - Γ s‖ ≤ length Γ t - length Γ s := by
  have root : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hs.1.trans hs.2⟩
  unfold length
  rw [intervalIntegral.integral_interval_sub_left (increment ac root ht).1.norm
    (increment ac root hs).1.norm,(increment ac hs ht).2]
  exact intervalIntegral.norm_integral_le_integral_norm l

lemma scale (ac : AbsolutelyContinuousOnInterval Γ 0 T)
    (mn : 0 ≤ M) : MapsTo (cost Γ M) (Icc 0 T) (Icc 0 (cost Γ M T)) := by
  intro t ht
  have h := ht.1.trans ht.2
  have a₀ := (norm_nonneg _).trans (segment ac ⟨le_rfl,h⟩ ht ht.1)
  have a₁ := (norm_nonneg _).trans (segment ac ht ⟨h,le_rfl⟩ ht.2)
  have z : length Γ 0 = 0 := by simp [length]
  unfold cost
  exact ⟨add_nonneg (mul_nonneg mn ht.1) (by linarith),
    add_le_add (mul_le_mul_of_nonneg_left ht.2 mn) (by linarith)⟩

lemma leg (ac : AbsolutelyContinuousOnInterval Γ 0 T) {y : ℝ → R3}
    (u : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖y t-y s‖ ≤ M*(t-s))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (l : s ≤ t) :
    ‖(y t-Γ t)-(y s-Γ s)‖ ≤ |cost Γ M t-cost Γ M s| := by
  rw [sub_sub_sub_comm]
  exact (norm_sub_le ..).trans ((add_le_add (u _ hs _ ht l) (segment ac hs ht l)).trans
    (by unfold cost;apply le_trans _ (le_abs_self _);right;ring))

lemma movement (ac : AbsolutelyContinuousOnInterval Γ 0 T) {y : ℝ → R3}
    (u : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖y t-y s‖ ≤ M*(t-s))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖(y t-Γ t)-(y s-Γ s)‖ ≤ |cost Γ M t-cost Γ M s| := by
  rcases le_total s t with l|l
  · exact leg ac u hs ht l
  rw [norm_sub_rev,abs_sub_comm]
  exact leg ac u ht hs l

end
end CoulombR12.ContactTube
