import CoulombR12.SignedFlight.Both
import CoulombR12.Intercept.Bound

/-! First entry up to a specified date on either side of a pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpArc
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}

theorem first_hit {r : ℝ → ℝ} (hx : ContinuousOn r (uIcc a b)) (haρ : p < r a) :
    ∃ c ∈ uIcc a b, (c = b ∨ r c = p) ∧ ∀ s ∈ uIcc a c, p ≤ r s := by
  let Bad := {t ∈ uIcc a b | r t ≤ p}
  by_cases hb : Bad.Nonempty
  · have hcB : IsCompact Bad := isCompact_Icc.of_isClosed_subset
      (hx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ ht => ht.1)
    obtain ⟨c, hc, hmin⟩ := hcB.exists_isMinOn hb (continuous_id.sub continuous_const).abs.continuousOn
    have hc' : c ∈ uIcc a b := hc.1
    have hcρ : r c ≤ p := hc.2
    have hdist (s : ℝ) (hs : s ∈ uIcc a c) (hsc : s ≠ c) : |s - a| < |c - a| := by
      rcases le_total a c with hac | hca
      · rw [uIcc_of_le hac] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hac)]
        exact sub_lt_sub_right (lt_of_le_of_ne hs.2 hsc) a
      · rw [uIcc_of_ge hca] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hca)]
        exact neg_lt_neg (sub_lt_sub_right (lt_of_le_of_ne hs.1 hsc.symm) a)
    have he : r c = p := by
      by_contra hne
      have hcρ' : r c < p := lt_of_le_of_ne hcρ hne
      have hval : p ∈ uIcc (r a) (r c) := by
        rw [uIcc_of_ge (hcρ.trans haρ.le)]
        exact ⟨hcρ, haρ.le⟩
      obtain ⟨s, hs, heq⟩ := intermediate_value_uIcc (hx.mono (uIcc_subset_uIcc left_mem_uIcc hc')) hval
      have hsB : s ∈ Bad := ⟨uIcc_subset_uIcc left_mem_uIcc hc' hs, heq.le⟩
      have hsc : s ≠ c := by
        intro heq'
        exact hne (by simpa only [heq'] using heq)
      exact (not_le_of_gt (hdist s hs hsc)) (hmin hsB)
    have hsafe (s : ℝ) (hs : s ∈ uIcc a c) : p ≤ r s := by
      by_cases hsc : s = c
      · rw [hsc, he]
      · by_contra! hlt
        exact (not_le_of_gt (hdist s hs hsc)) (hmin
          (show s ∈ Bad from ⟨uIcc_subset_uIcc left_mem_uIcc hc' hs, hlt.le⟩))
    exact ⟨c,hc',Or.inr he,hsafe⟩
  exact ⟨b,right_mem_uIcc,Or.inl rfl,fun s h => le_of_not_ge fun h' => hb ⟨s,h,h'⟩⟩

lemma center (a : ℝ) (ht : t ∈ uIcc s b) : |t-a| ≤ max |s-a| |b-a| := by
  have m₁ := (abs_le.mp (le_max_left |s-a| |b-a|))
  have m₂ := (abs_le.mp (le_max_right |s-a| |b-a|))
  rcases mem_uIcc.mp ht with h|h <;> rw [abs_le] <;> constructor <;>
    linarith [m₁.1,m₁.2,m₂.1,m₂.2,h.1,h.2]

end
end CoulombR12.JumpArc
