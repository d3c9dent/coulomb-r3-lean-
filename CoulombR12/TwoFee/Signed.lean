import CoulombR12.TwoFee.Receipt

/-! Ordinary pins do not depend on the chosen orientation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoFee
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open TreeVolume Restoration PinMoment
open TwoChords
open TwoChords.Residence (base thick)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n : ℕ} {N c R a T A H s t r u x p q P Q d E μ M α δ : ℝ}
    {z y : PhasePoint} {b j : RoughPin} {w C W : ℝ≥0∞}

lemma free_neg (N c R a T A t : ℝ) (z : PhasePoint) :
    TreeVolume.free N c R a T A (t,-z) = TreeVolume.free N c R a T A (t,z) := by
  have e : pre (t,-z) = (t,-(pre (t,z)).2) := by
    simp only [pre,Prod.fst_neg,Prod.snd_neg,smul_neg,neg_sub_neg]
    apply congrArg (fun u : PhasePoint => (t,u))
    apply Prod.ext
    · simp only [Prod.fst_neg, neg_sub]
    · rfl
  rw [TreeVolume.free,TreeVolume.free,e]
  simp only [FreePin.phase,Set.mem_ofPred_eq,TreeVolume.rate,TreeVolume.band,TreeVolume.start,TreeVolume.out,Prod.fst_neg,Prod.snd_neg,norm_neg]
  congr 1

lemma ordinary_signed (l : Spread.Sample N c R T a A) (v : Bin N z p q)
    (e : R+4 ≤ E) (a₀ : y = castPin t z ∨ y = -castPin t z)
    (nz : TreeVolume.free N c R a T A (t,y) ≠ 0) :
    Test E p q y ∧ TreeVolume.free N c R a T A (t,y) ≤ fee N T a A R * unit p q := by
  rcases a₀ with rfl|rfl
  · exact ordinary l v e nz
  rw [free_neg] at nz ⊢
  obtain ⟨b,h⟩ := ordinary l v e nz
  exact ⟨b.sign (.inr rfl),h⟩

lemma bridge_box (l : Spread.Sample N c R T a A) (e : R+4 ≤ E)
    (v : Bin N z p q) (r : 0 ≤ d) (s : d ≤ q)
    (nz : TreeVolume.free N c R a T A (t,castPin t z) ≠ 0)
    (k : ‖y-castPin t z‖ ≤ 2*d) : Test (E+2) (p+d) q y := by
  have pp : 0 ≤ p := (norm_nonneg _).trans v.p₁
  have b := (ordinary l v e nz).1
  simpa only [mul_one,one_mul] using b.approx (by linarith [l.rad])
    (le_add_of_nonneg_right r) (le_add_of_nonneg_left pp) s zero_le_one (by simpa using k)

end
end CoulombR12.TwoFee
