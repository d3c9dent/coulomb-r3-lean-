import CoulombR12.Kernels.Path

/-! Independent flight velocities on the entire extended interval. A velocity centre at a fixed endpoint can be replaced by zero only in an omitted, unit-scale test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ContactRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
open scoped Interval
open ProbabilityTheory
variable {B : IntervalBackground} {C p q p' q' s t b D L R lam : ℝ}
  {X V Z U V' U' : ℝ → R3} {J : Set ℝ} {z : PhasePoint}
  {skip left right : Bool} {k n : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

def position (B : IntervalBackground) (z : PhasePoint) (s : ℝ) := (B.Ψ 0 s z).1
def velocity (B : IntervalBackground) (z : PhasePoint) (s : ℝ) := (B.Ψ 0 s z).2
def speed (B : IntervalBackground) := B.C0+B.Emax

theorem speed_pos (B : IntervalBackground) : 0 < speed B :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le B.hC0) B.hEmax

theorem on_support (B : IntervalBackground) :
    ∀ᵐ z ∂phaseDensity (B.f 0), B.f 0 z ≠ 0 := by
  unfold phaseDensity
  rw [ae_withDensity_iff (B.hf_meas 0).ennreal_ofReal]
  exact Eventually.of_forall (fun z m h => m (by simp [h]))

theorem velocity_bound (hz : B.f 0 z ≠ 0) (d : J ⊆ Icc (-B.Tbar) B.T) :
    ∀ t ∈ J, ‖velocity B z t‖ ≤ speed B := by
  have hz_supp := B.hf_support 0 ⟨le_rfl, B.hT.le⟩ z hz
  have hv0 : ‖z.2‖ ≤ B.C0 := by linarith [norm_nonneg z.1]
  have h0_mem : (0 : ℝ) ∈ Icc (-B.Tbar) B.T := ⟨by linarith [B.hTbar], B.hT.le⟩
  have hvel_bound : ∀ u ∈ Icc (-B.Tbar) B.T, ‖(B.Ψ 0 u z).2‖ ≤ B.C0 + B.Emax := by
    intro u hu
    have hode : (B.Ψ 0 u z).2 - z.2 = ∫ r in (0 : ℝ)..u, B.EExt r (B.Ψ 0 r z).1 := by
      simpa only [IntervalBackground.EExt] using B.hΨ_ode_vel 0 h0_mem u hu z
    have hE_le : ∀ r ∈ uIoc (0 : ℝ) u, ‖B.EExt r (B.Ψ 0 r z).1‖ ≤ B.Emax := by
      intro r hr
      have hr_mem : r ∈ Icc (-B.Tbar) B.T := uIcc_subset_Icc h0_mem hu (uIoc_subset_uIcc hr)
      unfold IntervalBackground.EExt
      split_ifs with hneg
      · rw [norm_zero]; exact B.hEmax
      · exact B.hE_bound r ⟨le_of_not_gt hneg, hr_mem.2⟩ _
    have hint_le : ‖(B.Ψ 0 u z).2 - z.2‖ ≤ B.Emax * |u - 0| := by
      rw [hode]
      exact intervalIntegral.norm_integral_le_of_norm_le_const hE_le
    have habs_le : |u - 0| ≤ 1 := by
      rw [sub_zero, abs_le]
      exact ⟨by linarith [hu.1, B.hTbar_le, B.hT_le_one], hu.2.trans B.hT_le_one⟩
    have htri : ‖(B.Ψ 0 u z).2‖ ≤ ‖z.2‖ + ‖(B.Ψ 0 u z).2 - z.2‖ := by
      have h := norm_add_le z.2 ((B.Ψ 0 u z).2 - z.2)
      have heq : z.2 + ((B.Ψ 0 u z).2 - z.2) = (B.Ψ 0 u z).2 := by abel
      rwa [heq] at h
    nlinarith [B.hEmax]
  exact fun t ht => hvel_bound t (d ht)

def enlarge (B : IntervalBackground) (C : ℝ) := max C (2*speed B)
theorem positive (B : IntervalBackground) (C : ℝ) : 0 < enlarge B C :=
  lt_max_of_lt_right (mul_pos (by norm_num) (speed_pos B))

def centre (skip : Bool) (q : ℝ) (V : ℝ → R3) : ℝ → R3 :=
  if skip = true ∧ q = 1 then fun _ => 0 else V

theorem centre_meas (skip : Bool) (q : ℝ) (m : Measurable V) : Measurable (centre skip q V) := by
  unfold centre
  split
  · exact measurable_const
  · exact m

def Matches (B : IntervalBackground) (J : Set ℝ) (skip : Bool) (q : ℝ) (V V' : ℝ → R3) :=
  if skip = true ∧ q = 1 then ∀ t ∈ J, ‖V' t‖ ≤ speed B else V' = V

theorem endpoint (B : IntervalBackground) (J : Set ℝ) (skip : Bool) (q : ℝ) (V : ℝ → R3) :
    Matches B J skip q V (centre skip q V) := by
  unfold Matches centre
  split
  · exact fun _ _ => (norm_zero : ‖(0:R3)‖ = 0).trans_le (speed_pos B).le
  · rfl

theorem inner (skip : Bool) (q : ℝ) (hz : B.f 0 z ≠ 0) (d : J ⊆ Icc (-B.Tbar) B.T) :
    Matches B J skip q (velocity B z) (velocity B z) := by
  unfold Matches
  split
  · exact velocity_bound hz d
  · rfl

end
end CoulombR12.ContactRules
