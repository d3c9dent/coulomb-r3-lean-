import CoulombR12.MeasuredDetails.Launch

/-! Allow any fixed polynomial floor and any fixed bound on the impulse. -/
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

lemma speed (P : Density T) (D : ℝ) (jp : 0 < J) :
    ∃ R, 0 < R ∧ ∀ H : Force T, H.cost ≤ J → ∀ K ⊆ closedBall (0:PhasePoint) D, Speed P H K R := by
  obtain ⟨R,l,h⟩ := Returns.Chart.reference_range P D
  have gp := growth_pos P
  refine ⟨R+J*growth P,add_pos l (mul_pos jp gp),?_⟩
  intro H k K sub z m y t ht
  have a := h t ht _ (mem_closedBall_zero_iff.mp (sub m))
  have b := h t ht _ (mem_closedBall_zero_iff.mp (sub y))
  have u := H.stability P (left_mem_Icc.mpr (ht.1.trans ht.2)) ht z.1
  rw [dist_eq_norm] at u
  have w := u.trans (mul_le_mul_of_nonneg_right k gp.le)
  rw [Force.zero_go]
  exact ⟨(norm_snd_le _).trans_lt ((norm_le_norm_sub_add _ (P.move 0 t z.1)).trans_lt
    (by rw [add_comm];exact add_lt_add_of_lt_of_le a w)),b.trans (lt_add_of_pos_right _ (mul_pos jp gp))⟩


def Price (P : Density T) (K : Set PhasePoint) (d C B U τ δ J : ℝ) (n : ℕ) :=
  ∀ H : Force T, H.cost ≤ J → ∀ p q Q : ℝ, 0 < p → p ≤ B → (n:ℝ)^(-δ) ≤ q →
    q ≤ Q → volume (RelativeDate.Test P H K d (C*p) q (2*U*Q)) ≤
      ENNReal.ofReal (unitBallVolumeR3*p^3*((n:ℝ)^τ*q^2*multiplier H q)*Q)

theorem priced (h : Returns.returnCondition W P) (S : Threshold W μ)
    (dp : 0 < d) (D : ℝ) (cp : 0 < C) (bp : 0 < B) (up : 0 < U) (tp : 0 < τ) (c₁ : 0 < c)
    (dl : 0 < δ) (jp : 0 < J) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set PhasePoint, IsCompact K → K ⊆ closedBall 0 D →
      Buffered S c n K → Price P K d C B U τ δ J n := by
  obtain ⟨R,rp,g⟩ := speed P D jp
  filter_upwards [one_extra_dates h S rp (half_pos dp) (show 0 ≤ 2*(C*B) by positivity)
    (half_pos tp) dl c₁,Returns.absorb_constant (64*C^3/delay d U) tp,
    eventually_gt_atTop (0:ℕ)] with n y a hn K k b m H u p q Q pp pl l e
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have qp := (Real.rpow_pos_of_pos np _).trans_le l
  obtain ⟨i,t⟩ := occupancy (g H u K b) up dp (mul_pos cp pp) qp e k.measurableSet
  have w := y K k m H (2*(C*p)) (2*q) (by positivity) (by gcongr) (l.trans (by linarith))
  rw [← ENNReal.ofReal_toReal i]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (qp.trans_le e)).mp
  apply divide (delay_pos dp up) qp pp Returns.Overlap.unit_pos.le (multiplier_pos H qp).le _ a
  rw [←mul_div_assoc, mul_div_right_comm, mul_div_assoc]
  refine t.trans (w.trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (multiplier_le H qp)
    (by positivity)) (by positivity [Returns.Overlap.unit_pos])


end
end CoulombR12.MeasuredDetails
