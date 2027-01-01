import CoulombR12.JacobianDetails.Insertion
import CoulombR3.Section3.CoordinatesDelay

/-! Continuous time convolution by absolute distance and the double-integral bound at an arbitrary centre. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OrdinaryDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open JacobianDetails
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {P η X Y r : ℝ}
    {p q : V} {F : Path a (Op R3)} {k f h : ℝ → ℝ} {t u K m c : ℝ}

open Coordinates.Layout (moment_int moment_shift)

def distance (a : ℝ) (k : ℝ → ℝ) (t : ℝ) := ∫ v in Icc 0 a, |v-t| * k v

lemma distance_nn (M : Dominates F k) (t : ℝ) : 0 ≤ distance a k t :=
  setIntegral_nonneg measurableSet_Icc fun _ ht => mul_nonneg (abs_nonneg _) (M.nonneg ht)

lemma distance_lip (M : Dominates F k) (k₀ : (∫ v in Icc 0 a, k v) ≤ K) :
    Continuous (distance a k) := by
  have hn := (setIntegral_nonneg measurableSet_Icc fun v hv => M.nonneg hv).trans k₀
  have h : LipschitzWith ⟨K,hn⟩ (distance a k) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,Real.dist_eq,abs_le]
    have i : distance a k t ≤ |t-s| * K+distance a k s := moment_shift M k₀ (c:=s) le_rfl t
    have j : distance a k s ≤ |s-t| * K+distance a k t := moment_shift M k₀ (c:=t) le_rfl s
    rw [abs_sub_comm t] at i
    change -(K * |s-t|) ≤ _ ∧ _ ≤ K * |s-t|
    constructor <;> linarith
  exact h.continuous

theorem double (M : Dominates F k) (k₀ : (∫ v in Icc 0 a, k v) ≤ K)
    (m₀ : (∫ v in Icc 0 a, |v-c| * k v) ≤ m) :
    IntegrableOn (fun t => k t * distance a k t) (Icc 0 a) ∧
    (∫ t in Icc 0 a, k t * (∫ v in Icc 0 a, |v-t| * k v)) ≤ 2*K*m := by
  have nz : 0 ≤ m := (distance_nn M c).trans m₀
  have nk := (setIntegral_nonneg measurableSet_Icc fun _ h => M.nonneg h).trans k₀
  have v := (M.1.mul (distance_lip M k₀).continuousOn).integrableOn_Icc (μ:=volume)
  have i := (moment_int M c).const_mul K
  have j := (M.1.integrableOn_Icc (μ:=volume)).const_mul m
  refine ⟨v,(setIntegral_mono_on v (i.add j) measurableSet_Icc (fun t ht => ?_)).trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left (moment_shift M k₀ m₀ t) (M.nonneg ht)).trans_eq
      (by simp only [Pi.add_apply];ring)
  simp only [Pi.add_apply]
  rw [integral_add i j,integral_const_mul,integral_const_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left m₀ nk)
    (mul_le_mul_of_nonneg_left k₀ nz)).trans_eq (by ring)

end
end CoulombR12.OrdinaryDetails
