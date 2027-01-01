import CoulombR12.Comparison.Scales

/-! Use three enlargements of the original iid core. The test at the middle layer has a fixed velocity bound independent of the threshold. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

variable (F) (S : Threshold W (Initial.law F.extended))

def region (c : ℝ) (n j : ℕ) := S.layer (F.extended.f 0) n c j
def bound (F : FlowData a T) (c : ℝ) := F.c₀ + 3*c

theorem range (cp : 0 < c) (n j : ℕ) (b : j ≤ 3) :
    LaunchTest.Range (region F S c n j) (bound F c) := by
  have k : (j:ℝ) ≤ 3 := by exact_mod_cast b
  have p := S.pos n
  refine ⟨(S.compact_layer (Initial.initial_compact F) n c j).isClosed,
    by unfold bound; linarith [F.hc₀],?_⟩
  rintro x ⟨y,e,h⟩
  have u : (j:ℝ)*(c*S.s n) ≤ 3*c :=
    (mul_le_mul_of_nonneg_right k (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right cp.le (S.bound n)) (by norm_num))
  rw [←dist_zero_right,bound,add_comm]
  exact (dist_triangle x y 0).trans (add_le_add (h.trans u) (Initial.inner_bound F S n e))

theorem safe : ∃ c : ℝ, 0 < c ∧ ∀ n j : ℕ, j ≤ 3 → ∀ z ∈ region F S c n j,
    S.s n/2 ≤ W.θ z ∧ S.s n/2 ≤ W.Γ z :=
  S.layers (Initial.initial_compact F) 3

theorem gap (cp : 0 < c) :
    ∀ᶠ n : ℕ in atTop, growth F.toDensity * drift n ≤ c * S.s n ∧
      (n:ℝ)^Jump.freeExp + error n ≤ c * S.s n := by
  filter_upwards [S.beats zero_le_one (show (0:ℝ) < 0.03 by norm_num) (growth F.toDensity/c),
    S.beats zero_le_one (show (0:ℝ) < 0.0015 by norm_num) (2/c),
    eventually_ge_atTop 1] with n b h i
  rw [Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ cp,mul_comm (S.s n)] at b h
  have e : error n ≤ (n:ℝ)^Jump.freeExp :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast i) (by norm_num [Jump.freeExp])
  rw [two_mul] at h
  exact ⟨b,(add_le_add le_rfl e).trans h⟩

theorem padded (b : (n:ℝ)^Jump.freeExp + error n ≤ c * S.s n)
    {z w : PhasePoint} (h : w ∈ Initial.inner F S n) (k : dist z w ≤ error n) :
    Jump.padded (region F S c n 1) ((n:ℝ)^Jump.freeExp) z := by
  intro v x
  have a := (dist_triangle v z w).trans ((add_le_add (mem_closedBall.mp x) k).trans b)
  exact S.next_layer (j:=0) (by rw [S.start_layer]; exact h) a


end
end CoulombR12.Comparison
