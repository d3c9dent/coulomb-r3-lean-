import CoulombR12.InitialMarks.Powers
import CoulombR12.Route.Rates

/-! The full triple estimate at p=(3-b)/2, with explicit polynomial decay and the parent's region retained. -/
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

theorem paid (F : FlowData a T) (ha : 0 < A) (g : fineMark ψ) (hp : 14/10 ≤ p) :
    ∀ᶠ n : ℕ in atTop, triple F n A ψ p ≤ (n:ℝ)^(-ud) := by
  have f := first_nn F
  have q := coeff_nn F ha p
  have d : -(2*ud) < -ud := by linarith [ud_pos]
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (Route.absorb (firstFee F * coeff F A p) 1 (mul_nonneg f q) d)] with n hn a
  have n3 : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  rw [Real.rpow_one] at a
  refine le_trans ?_ a
  unfold triple
  refine (mul_le_mul_of_nonneg_left (sibling_cost F n3 ha g hp) (by positivity :
    0 ≤ (n:ℝ)^3 * (firstFee F * (n:ℝ)^(-2+60*ψ)))).trans (le_of_eq ?_)
  have e : (n:ℝ)^3 * (n:ℝ)^(-2+60*ψ) * (n:ℝ)^(-1-60*ψ-2*ud) =
      (n:ℝ)^(-(2*ud)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add np,←Real.rpow_add np]
    congr 1
    push_cast
    ring
  rw [← e]
  ring

theorem three_labels (F : FlowData a T) (g : fineMark ψ) (ha : 0 < A)
    (bp : 0 < b) (bh : b ≤ 1/10)
    (h : returnCondition W F.toDensity) (S : Threshold W (law F.extended)) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) :
    ∀ᶠ n : ℕ in atTop, ∀ {J : Set PhasePoint}, Region F S c n J →
      samples F.extended (Fin n) (adjacent F n A ψ J) ≤
        ENNReal.ofReal (triple F n A ψ (InitialDetails.order b)) ∧
      triple F n A ψ (InitialDetails.order b) ≤ (n:ℝ)^(-ud) := by
  obtain ⟨a,v⟩ := InitialDetails.order_range bp bh
  have z : 14/10 ≤ InitialDetails.order b := by unfold InitialDetails.order;linarith
  filter_upwards [bound F g ha (zero_lt_one.trans a) v h S cp buf,paid F ha g z] with n u d J r
  exact ⟨u r,d⟩

end
end CoulombR12.InitialMarks
