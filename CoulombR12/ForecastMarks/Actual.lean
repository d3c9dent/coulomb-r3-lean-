import CoulombR12.ForecastMarks.Slow
import CoulombR12.ForecastMarks.Cases

/-! One conditional probability bound for each physical forecast mark bin, with the slow phase ball included. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForecastMarks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open Passages Passages.Marks Initial Fan
open scoped Initial
variable {a T N Q R L D : ℝ} {K K' : Set PhasePoint} {z : PhasePoint} {n k : ℕ}
    {F : FlowData a T}
set_option synthInstance.maxSize 8192

def cost (F : FlowData a T) (R : ℝ) := toll F.extended + fee F R

theorem forecast (F : FlowData a T) (rh : 1 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℝ, 0 < Q → Q ≤ 1 →
    ∀ K K' : Set PhasePoint, K ⊆ closedBall 0 R → ∀ L D k z, Parent F K K' L D k n z →
      (law F.extended).real (branch F n shift K Q z) ≤
        fee F R * Fan.scale n ^ 2 * ((n:ℝ)^(-3*ud)+(n:ℝ)^(-regularity)) := by
  filter_upwards [second F rh,eventually_ge_atTop (1:ℕ)] with n high hn Q qp qu K K' kr L D k z h
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  exact PathDetails.mark_cost np (nonnegative F R) qp _
    (fun _ => first F z np qp rh kr) (fun a => high Q a qu K K' kr L D k z h)

theorem both (F : FlowData a T) (rh : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ Q : ℝ, 0 < Q → Q ≤ 1 →
    ∀ K K' : Set PhasePoint, K ⊆ closedBall 0 R → ∀ L D k z, Parent F K K' L D k n z →
      (law F.extended).real (near n shift z ∪ branch F n shift K Q z) ≤
        C * Fan.scale n ^ 2 * ((n:ℝ)^(-3*ud)+(n:ℝ)^(-regularity)) := by
  have a := toll_nonneg F.extended
  have c := nonnegative F R
  refine ⟨1 + cost F R,by unfold cost; positivity,?_⟩
  filter_upwards [forecast F rh,eventually_gt_atTop (1:ℕ)] with n e hn Q qp qu K K' kr L D k z h
  have l : 1 < (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans l
  refine (measureReal_union_le _ _).trans ((add_le_add (slow F z l)
    (e Q qp qu K K' kr L D k z h)).trans ?_)
  calc
    _ ≤ toll F.extended * Fan.scale n ^ 2 * ((n:ℝ)^(-3*ud)+(n:ℝ)^(-regularity)) +
        fee F R * Fan.scale n ^ 2 * ((n:ℝ)^(-3*ud)+(n:ℝ)^(-regularity)) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (by positivity)) le_rfl
    _ = cost F R * Fan.scale n ^ 2 * ((n:ℝ)^(-3*ud)+(n:ℝ)^(-regularity)) := by
      unfold cost
      ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left one_pos.le

end
end CoulombR12.ForecastMarks
