import CoulombR12.Launch.Transfer
import CoulombR12.Launch.First

/-! The launch test against all targets is small for unforced launch
curves outside the single exceptional set given by W. The polynomial
margin is retained uniformly over all intermediate bins. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace LaunchTest
open Returns Exceptional
variable {T R s t u a d p q r A c η δ L C D b : ℝ} {P : Density T} {K K' : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {Z X Y : Curve} {n m : ℕ} {z : PhasePoint}
attribute [local irreducible] Density.move


def ordinary (P : Density T) (z : PhasePoint) : Curve :=
  ⟨fun t => (P.move 0 t z).1,(P.curve_cont 0 z).fst⟩

theorem full (P : Density T) (k : Range K L) (tn : 0 ≤ T) (d p : ℝ)
    (z : PhasePoint) (Z : Curve) :
    reg P K L d p T (ordinary P z) Z = mass P K Z d p z := by
  rw [integral P k d p (right_mem_Icc.mpr tn)]
  rfl

def fine (N : ℕ) := (N:ℝ) ^ (-(0.499:ℝ))
def coarse (N : ℕ) := (N:ℝ) ^ (-(0.001:ℝ))
def tolerance (N : ℕ) := (N:ℝ) ^ (-(0.000000000001:ℝ))
def split (N : ℕ) := (N:ℝ) ^ (-(0.000000000000001:ℝ))

lemma bin_scale (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, x ≤ 1-0.00001 →
      C * (N:ℝ)^(-(0.499:ℝ)*(1-x)) ≤ (N:ℝ)^(-(0.000004:ℝ)) := by
  filter_upwards [Subpower.const C 0.0000009 (by norm_num),eventually_gt_atTop 0] with N h i x b
  have np : 0 < (N:ℝ) := by exact_mod_cast i
  have u : 1 ≤ (N:ℝ) := by exact_mod_cast i
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N:ℝ)^(-(0.499:ℝ)*(1-x)))).trans
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le u (by linarith)

lemma budget (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ (N:ℝ)^(-(0.000004:ℝ)) →
      C * p^(0.000001:ℝ) < tolerance N := by
  filter_upwards [Subpower.const C 0.000000000002 (by norm_num),eventually_gt_atTop 1] with N h i p f b
  have np : 1 < (N:ℝ) := by exact_mod_cast i
  have u := zero_lt_one.trans np
  refine lt_of_le_of_lt (mul_le_mul h (Real.rpow_le_rpow f.le b (by norm_num : (0:ℝ) ≤ 0.000001))
    (by positivity) (by positivity)) ?_
  rw [←Real.rpow_mul u.le,←Real.rpow_add u,tolerance]
  exact Real.rpow_lt_rpow_of_exponent_lt np (by norm_num)

theorem weighted (tn : 0 ≤ T) (ln : 0 ≤ L) (dn : 0 ≤ D)
    (dp : 0 < d) (h : returnCondition W P) (S : Threshold W μ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ K : Set PhasePoint,
      Range K L → (∀ z ∈ K, S.s N/2 ≤ W.Γ z) →
      ∀ p : ℝ, 0 < p → p ≤ (N:ℝ)^(-(0.000004:ℝ)) →
      ∃ B : Set PhasePoint, MeasurableSet B ∧ volume B ≠ ⊤ ∧ volume.real B ≤ C*p^(2.03:ℝ) ∧
        ∀ z, ‖z‖ ≤ L → z ∉ B → test P K L d D n p (ordinary P z) T < tolerance N := by
  obtain ⟨C,c,e⟩ := weighted_exceptional tn ln dn dp h S (by norm_num : (0:ℝ)<0.000004) n
  refine ⟨C,c,?_⟩
  filter_upwards [e,budget C] with N a b K k m p pp j
  obtain ⟨B,r,g,v,y⟩ := a K k.closed k.bound m p pp j
  refine ⟨B,r,g,v,?_⟩
  intro z w vz
  refine lt_of_le_of_lt (test_le (by positivity) ?_) (b p pp j)
  intro Z u
  rw [full P k tn]
  exact y z w vz Z u

theorem exclude (h : ∀ a ∈ Icc 0 s, dist (X a) (ordinary P z a) ≤ r)
    (k : buffer K K' (growth P*r)) (b : growth P*r+p ≤ q)
    (dn : 0 ≤ D) (rn : 0 ≤ r) (pn : 0 ≤ p) (st : s ≤ T)
    (u : test P K' L d D n q (ordinary P z) T < A) :
    test P K L d D n p X s < A :=
  lt_of_le_of_lt ((test_transfer h k b dn rn pn).trans (monotone _ _ _ _ _ _ _ _ st)) u

end LaunchTest
end
end CoulombR12
