import CoulombR12.FirstMoment.Absolute

/-! An interior anchor on a compact interval, the actual oscillation of g and restriction to a segment containing the anchor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.MomentDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {x v g F : ℝ → R3} {w : ℝ → ℝ} {a b t s c d u C E B H : ℝ}

/-- Assumptions on the full interval. The anchor s can lie anywhere,
and the pointwise velocity identity is in oriented integral form. -/
structure Data (x v g F : ℝ → R3) (w : ℝ → ℝ) (a b s : ℝ) : Prop where
  anchor : s ∈ Icc a b
  ac : AbsolutelyContinuousOnInterval x a b
  deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (v t) t
  meas : AEStronglyMeasurable F (volume.restrict (Icc a b))
  integ : IntervalIntegrable w volume a b
  nonneg : ∀ t ∈ Icc a b, 0 ≤ w t
  law : ∀ t ∈ Icc a b, v t = v s + (g t - g s) + ∫ u in s..t, F u
  size : ∀ t ∈ Icc a b, ‖F t‖ ≤ w t * ‖x t‖
  perturb : ∃ D : ℝ, ∀ t ∈ Icc a b, ‖g t‖ ≤ D

def osc (g : ℝ → R3) (a b : ℝ) :=
  sSup ((fun p : ℝ × ℝ => ‖g p.1 - g p.2‖) '' (Icc a b ×ˢ Icc a b))

def initial (v g : ℝ → R3) (a b s : ℝ) := ‖v s‖ + osc g a b

def moment (w : ℝ → ℝ) (a b c : ℝ) := ∫ t in a..b, |t-c| * w t

def total (v F : ℝ → R3) (a b : ℝ) :=
  sSup ((fun t => ‖v t‖) '' Icc a b) + ∫ t in a..b, ‖F t‖

variable (h : Data x v g F w a b s)
include h

lemma step (ht : t ∈ Icc a b) : ‖v s‖ + ‖g t-g s‖ ≤ initial v g a b s := by
  obtain ⟨D,r⟩ := h.perturb
  refine add_le_add le_rfl (le_csSup ⟨D+D,?_⟩ ⟨(t,s),⟨ht,h.anchor⟩,rfl⟩)
  rintro _ ⟨p,⟨h₁,h₂⟩,rfl⟩
  exact (norm_sub_le ..).trans (add_le_add (r _ h₁) (r _ h₂))

lemma initial_nn : 0 ≤ initial v g a b s :=
  (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (step h h.anchor)

lemma force : IntervalIntegrable F volume a b := by
  have ab := h.anchor.1.trans h.anchor.2
  have hx := h.ac.continuousOn.norm
  rw [uIcc_of_le ab] at hx
  have hw := h.integ
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ab] at hw ⊢
  apply Integrable.mono' (hw.mul_continuousOn hx isCompact_Icc) h.meas
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact h.size t ht

lemma weight_nn : 0 ≤ ∫ t in a..b, w t :=
  intervalIntegral.integral_nonneg (h.anchor.1.trans h.anchor.2) h.nonneg

lemma restrict (hs : s ∈ Icc c d) (l : Icc c d ⊆ Icc a b) :
    Data x v g F w c d s := by
  have u : uIcc c d ⊆ uIcc a b := by
    rwa [uIcc_of_le (hs.1.trans hs.2),uIcc_of_le (h.anchor.1.trans h.anchor.2)]
  exact ⟨hs,h.ac.mono u,ae_restrict_of_ae_restrict_of_subset l h.deriv,
    h.meas.mono_measure (Measure.restrict_mono l le_rfl),h.integ.mono_set u,
    fun _ ht => h.nonneg _ (l ht),fun _ ht => h.law _ (l ht),fun _ ht => h.size _ (l ht),
    h.perturb.imp (fun _ z _ ht => z _ (l ht))⟩

end
end CoulombR12.MomentDetails
