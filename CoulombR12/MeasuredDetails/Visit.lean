import CoulombR12.MeasuredDetails.Translate

/-! Uniform relative speed from a single fixed launch, with the force on either branch. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MeasuredDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Background
open Passages Returns
open KeplerVolume (Sample clock)
open TreeVolume (pre)
open DatedForce (data launch phases arrange)
open Returns.Chart (gap multiplier)
variable {T a t p q Q d N A v C : ℝ} {P : Density T} {H : Force T}
    {K : Set PhasePoint} {o : Bool} {x y u z : R3}

open DatedForce (Visit Speed delay delay_pos divide folded)
open RelativeDate (Test occupancy)
open Returns.Chart (one_extra_dates multiplier_pos multiplier_le)
attribute [local irreducible] Density.move Force.go
variable {D R B τ c U J L δ : ℝ} {n : ℕ} {W : Weights} {μ : Measure PhasePoint}
  {F : FlowData a T}

lemma test_pin {X : Sample} (h : Allowed P H o K d C p q Q X)
    (cp : 0 < C) (qp : 0 < Q) (l : p ≤ C*Q) (imp : H.cost ≤ C*Q) :
    (data P H o (relative X),|(relative X).2.1|) ∈
      RelativeDate.Test P H K d (C*p) q (2*(growth P*(1+C))*(C*Q)) := by
  let j := relative X
  have ht : j.2.1 ∈ Icc 0 T := h.time
  have at₁ := RelativeDate.init P H o (x:=j) (ht.1.trans ht.2) ht.2
  dsimp only at at₁
  rw [max_eq_left ht.1] at at₁
  have p₁ : ‖(TreeVolume.pre j.2).2.1‖ ≤ C*p := by
    simp only [TreeVolume.pre,min_eq_right ht.1,zero_smul,sub_zero]
    exact h.shift
  have src : dist (phases o j).1 (phases o j).2 ≤ (1+C)*(C*Q) := by
    have e : dist (phases o j).1 (phases o j).2 = ‖(TreeVolume.pre j.2).2‖ := by
      cases o <;> simp [phases,arrange,dist_eq_norm]
    rw [e,Prod.norm_def]
    have vel : ‖(TreeVolume.pre j.2).2.2‖ ≤ C*Q := h.delta
    exact max_le (p₁.trans (by nlinarith [mul_le_mul_of_nonneg_left l cp.le]))
      (vel.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have v : H.cost ≤ (1+C)*(C*Q) :=
    imp.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have start : dist (H.go P 0 j.2.1 (data P H o j).1)
      (P.move 0 j.2.1 (data P H o j).2) ≤ (1+C)*(C*Q) := by
    rwa [at₁.1,at₁.2]
  change (data P H o j,|j.2.1|) ∈ _
  rw [abs_of_nonneg ht.1]
  constructor
  · have e : data P H o j = launched P H o X := dated h.time
    refine ⟨e.symm ▸ h.first,e.symm ▸ h.second,ht,?_,?_⟩
    · rw [gap,Force.zero_go,at₁.1,at₁.2,RelativeDate.spatial]
      exact p₁
    rw [e]
    exact h.visit
  intro t b
  rw [Force.zero_go]
  refine (le_max_right ..).trans ((Chart.all_times v ht start b).trans_eq ?_)
  ring

end
end CoulombR12.MeasuredDetails
