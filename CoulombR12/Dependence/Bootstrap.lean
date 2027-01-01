import CoulombR12.Dependence.Right

/-! Bootstrap of the C¹ error on any existing prefix of the perturbed solution. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

lemma start (le : S ≤ T) (sn : 0 ≤ S) (dp : 0 < δ) (g : Supported (Q.f 0) R)
    (h : Near (P.f 0) (Q.f 0) δ) : Close P Q 0 (envelope P R δ 0) := by
  have tn := sn.trans le
  have u : ∀ s ∈ Icc (0:ℝ) 0, Supported (Q.f s) (radius P R) := by
    intro s hs
    rw [le_antisymm hs.2 hs.1]
    exact fun z ne => (g z ne).trans (initial_radius P tn R)
  refine (compare (left_mem_Icc.mpr tn) (left_mem_Icc.mpr sn) (le_max_left ..) u h).mono ?_
  rw [envelope,mul_zero,Real.exp_zero,mul_one]
  have e := growth_one P tn
  have a := multiplier_pos (radius P R)
  calc
    _ ≤ multiplier (radius P R) * growth P * δ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right a.le e) dp.le
    _ ≤ _ := by
      have f := growth_pos P
      linarith only [mul_pos (mul_pos a f) dp]

theorem bootstrap (le : S ≤ T) (sn : 0 ≤ S) (dp : 0 < δ)
    (b : envelope P R δ T ≤ 1) (g : Supported (Q.f 0) R) (h : Near (P.f 0) (Q.f 0) δ) :
    Prefix P Q (envelope P R δ) S := by
  have m := envelope_mono P R dp
  have a (s) (hs : s ∈ Icc 0 S) := (m (hs.2.trans le)).trans b
  refine ⟨le,right_mem_Icc.mpr sn,a,?_⟩
  suffices Icc 0 S ⊆ {s | Close P Q s (envelope P R δ s)} from fun _ hs => this hs
  refine (closed P Q le (envelope_cont P R δ)).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (start le sn dp g h) ?_
  intro t ht k
  have q : Prefix P Q (envelope P R δ) t :=
    ⟨le,Ico_subset_Icc_self ht,fun s hs => a s (Icc_subset_Icc_right ht.2.le hs),
      fun _ hs => k hs⟩
  exact right le ht m (envelope_pos P R dp _) (improve q g h)

end
end CoulombR12.Dependence
