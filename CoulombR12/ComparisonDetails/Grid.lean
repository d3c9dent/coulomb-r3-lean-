import CoulombR12.Branch.Endpoints

/-! Exact grid loss and number of dates, including a possible right endpoint. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ComparisonDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {N K L C D r R t b a η ρ T δ : ℝ}
set_option synthInstance.maxSize 8192

lemma mesh (cn : 0 ≤ C) (hp : 0 < η) {X Z : ℝ → R3}
    (x : Branch.Speed X T C) (z : Branch.Speed Z T C)
    (ht : t ∈ Icc 0 T) (i : ‖X t-Z t‖ ≤ C*η) :
    ∃ m : Fin (⌊T/η⌋₊+1), let s := (m:ℝ)*η
      s ∈ Icc 0 T ∧ s ≤ t ∧ t < s + η ∧
      ‖X s-Z s‖ ≤ ‖X t-Z t‖ + 2*C*(t-s) ∧ ‖X t-Z t‖ + 2*C*(t-s) ≤ 3*C*η := by
  let m := ⌊t/η⌋₊
  have hm : m < ⌊T/η⌋₊+1 := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hp.le))
  let s := (m:ℝ)*η
  have l : s ≤ t := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht.1 hp.le))
  have r : t < s+η := by
    have k : t < (↑m+1)*η := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    rwa [add_mul,one_mul] at k
  have hs : s ∈ Icc 0 T := ⟨by unfold s;positivity,l.trans ht.2⟩
  refine ⟨⟨m,hm⟩,hs,l,r,?_,?_⟩
  · change ‖X s-Z s‖ ≤ ‖X t-Z t‖ + 2*C*(t-s)
    have d := dist_triangle (X s) (X t) (Z s)
    have e := dist_triangle (X t) (Z t) (Z s)
    simp only [dist_eq_norm] at d e
    have a := x s hs t ht
    have b := z t ht s hs
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr l)] at a
    rw [abs_of_nonneg (sub_nonneg.mpr l)] at b
    linarith only [a,b,d,e]
  · change ‖X t-Z t‖ + 2*C*(t-s) ≤ _
    linarith only [i,mul_le_mul_of_nonneg_left (show t-s ≤ η by linarith) cn]

lemma mesh_sum (tn : 0 ≤ T) (hp : 0 < η) (hu : η ≤ 1) (kn : 0 ≤ K) :
    (∑ _m : Fin (⌊T/η⌋₊+1), K*η^3) ≤ (T+1)*K*η^2 := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have l := Nat.floor_le (div_nonneg tn hp.le)
  calc
    _ ≤ (T/η + 1)*(K*η^3) := by gcongr
    _ = (T+η)*K*η^2 := by field_simp
    _ ≤ _ := by gcongr

end
end CoulombR12.ComparisonDetails
