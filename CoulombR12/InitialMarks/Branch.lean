import CoulombR12.RankStart.Joint
import CoulombR12.InitialDetails.Heavy

/-! Keep the actual slow and fast powers per forecast bin, without inserting a reciprocal velocity weight. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialMarks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial Passages.Marks
variable {n k : ℕ} {a T b C D N A R Q c L ψ η p : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {x z : PhasePoint} {K K' J : Set PhasePoint}
  {S : Threshold W (law F.extended)}
set_option synthInstance.maxSize 8192

def binFee := 2+(Real.log 2)⁻¹

lemma binFee_pos : 0 < binFee := by
  unfold binFee
  positivity [Real.log_pos (by norm_num : (1:ℝ) < 2)]

theorem bin_log (h : 3 ≤ N) (ψ : ℝ) :
    ((bins N ψ).card:ℝ) ≤ binFee*Real.log N := by
  have l := (one_lt_log_of_three_le h).le
  have d := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have g : 0 ≤ Real.logb 2 N := by rw [Real.logb]; exact div_nonneg (by linarith) d.le
  have e : (bins N ψ).card ≤ ⌈Real.logb 2 N⌉₊+1 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have f := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_add,Nat.cast_one] at f
  have u := Nat.ceil_lt_add_one g
  rw [Real.logb,div_eq_mul_inv] at f u
  unfold binFee
  linarith

def scale (N ψ : ℝ) :=
  N^(-1+2*ψ) * (N^(-(3*ud))+N^(-regularity))

lemma scale_pos (h : 0 < N) (ψ : ℝ) : 0 < scale N ψ := by
  unfold scale
  positivity

theorem branch (F : FlowData a T) (rh : 1 ≤ R) (pp : 0 < ψ) (small : ψ ≤ ud) :
    ∀ᶠ n : ℕ in atTop, ∀ {K K' : Set PhasePoint} {L D : ℝ} {k : ℕ} {z : PhasePoint},
      K ⊆ closedBall 0 R → Parent F K K' L D k n z →
        ∀ Q, cutoff n ψ ≤ Q → Q ≤ 1 →
        volume (Initial.branch F n ψ K Q z) ≠ ⊤ ∧
          volume.real (Initial.branch F n ψ K Q z) ≤ price F R * scale n ψ := by
  filter_upwards [fits F small,eventually_ge_atTop 1] with n g h K K' L D k z kr par Q q t
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have np := zero_lt_one.trans_le l
  have qp := (cutoff_pos np ψ).trans_le q
  unfold scale
  rw [← mul_assoc]
  rcases le_total Q ((n:ℝ)^(-ud)) with u|u
  · obtain ⟨a,f⟩ := ordinary_cap (ψ:=ψ) F z np qp rh kr
    have b := pow_le_pow_left₀ qp.le u 3
    rw [← Real.rpow_mul_natCast np.le,show -ud*↑(3:ℕ) = -(3*ud) by push_cast;ring] at b
    exact ⟨a,f.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
      (b.trans (le_add_of_nonneg_right (by positivity))) (by positivity)
      (mul_nonneg (price_nn F R) (by positivity)))⟩
  obtain ⟨a,f⟩ := improved_cap F l pp q t rh kr (g Q u) par
  exact ⟨a,f.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    (le_add_of_nonneg_left (by positivity)) (by unfold LaunchTest.tolerance; positivity)
    (mul_nonneg (price_nn F R) (by positivity)))⟩

end
end CoulombR12.InitialMarks
