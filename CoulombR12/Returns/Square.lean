import CoulombR12.Returns.Translation
import CoulombR12.Returns.Scales

/-! Square estimate for a translated flight with a prescribed extra force.
The loss is uniform over launches, forces, compact layers and radii. -/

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

open Overlap (common common_meas)
variable {D B : ℝ} {n : ℕ}

/-- Γ stays above the threshold on one additional layer. -/
def Buffered (S : Threshold W μ) (c : ℝ) (n : ℕ) (K : Set PhasePoint) :=
  ∀ z ∈ tube K (c*S.s n), S.s n/2 ≤ W.Γ z

theorem layer_buffer {f : PhasePoint → ℝ} (S : Threshold W μ)
    (hp : HasCompactSupport f) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n j : ℕ, j < m → Buffered S c n (S.layer f n c j) := by
  obtain ⟨c,cp,h⟩ := S.layers hp m
  refine ⟨c,cp,?_⟩
  rintro n j l z ⟨w,hw,e⟩
  exact (h n _ l z (S.next_layer hw e)).2

def flightFactor (P : Density T) := 4 + 2*growth P

theorem flightFactor_pos (P : Density T) : 0 < flightFactor P := by
  unfold flightFactor
  positivity [growth_pos P]

theorem flight_power (h : returnCondition W P) (S : Threshold W μ)
    (hR : 0 < R) (hd : 0 < d) (hD : 0 ≤ D) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Set PhasePoint) (m : IsCompact K), Buffered S c n K →
      ∀ (H : Force T) (b : Offset D) (r : ℝ), (n:ℝ)^(-B) ≤ r →
      (tests T R d).real (common (flight P H b m.measurableSet)
        (flight P H b m.measurableSet) (4*r)) ≤ (n:ℝ)^η * (r+H.cost)^3 := by
  have gp := growth_pos P
  have fp := flightFactor_pos P
  filter_upwards [scale_integral h S (add_pos_of_pos_of_nonneg hR hD) hd (half_pos he) hB,
    large_shift (tests T R d) S (half_pos he) hc,
    absorb_constant (flightFactor P ^ 3) he,eventually_gt_atTop 0] with n i j k hn K m y H b r hr
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have rp := (Real.rpow_pos_of_pos np _).trans_le hr
  have hp := H.cost_nn
  let l := 4*r+2*H.cost*growth P
  have le : r ≤ l := by unfold l; linarith [mul_nonneg hp gp.le]
  have up : l ≤ flightFactor P * (r+H.cost) := by
    unfold l flightFactor
    nlinarith [mul_nonneg gp.le rp.le]
  have t : (n:ℝ)^(η/2) * l^3 ≤ (n:ℝ)^η * (r+H.cost)^3 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp.le.trans le) up 3)
      (Real.rpow_nonneg np.le (η/2))).trans
    rw [mul_pow,← mul_assoc,mul_comm _ (flightFactor P ^ 3)]
    exact mul_le_mul_of_nonneg_right k (by positivity)
  refine le_trans ?_ t
  rcases le_total (H.cost*growth P) (c*S.s n) with a|a
  · let L := tube K (H.cost*growth P)
    have x : ∀ z ∈ L, S.s n/2 ≤ W.Γ z := by
      rintro z ⟨w,hw,u⟩
      exact y z ⟨w,hw,u.trans a⟩
    exact (flight_square P H b hD m.measurableSet (compact_tube m _).measurableSet
      Subset.rfl (4*r)).trans (i L x l (hr.trans le))
  exact j _ l (a.trans (by unfold l; linarith [mul_nonneg hp gp.le]))

end Returns
end
end CoulombR12
