import CoulombR12.ImpulseDetails.Maxima

/-! Both parts of (TVu) with the same explicit constant depending only on the group size and the actual relative-energy oscillation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ImpulseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {k k₀ : ℕ} {S : GroupSystem k} {P : TestGroup k}
  {a b d t r s u c Y g U M C L G A E Q : ℝ}
  {i j : Fin k} {B : Set ℝ}

def factor (k : ℕ) : ℝ := 2*(k:ℝ)^4 + 2*(k:ℝ)^2 + k

def oscillation (S : GroupSystem k) :=
  sSup ((fun ab : ℝ × ℝ => |S.H_val ab.2 - S.H_val ab.1|) '' (S.J ×ˢ S.J))

theorem gap_bound (S : GroupSystem k) (i j : Fin k) :
    (eVariationOn (gap S i j) S.J).toReal ≤ 2*S.A_val + work S :=
  (difference S i j).2.trans (S.uDiff_variation_bound i j (spread_int S.hF_int)
    (fun u v t _ => below S.F u v t))

theorem all_gaps (S : GroupSystem k) :
    (∑ i, ∑ j, (eVariationOn (gap S i j) S.J).toReal) ≤
      (k:ℝ)^2 * (2*S.A_val + work S) := by
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun j _ => gap_bound S i j))).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem total (S : GroupSystem k) (gp : 0 ≤ g) (h : ∀ i, ∀ t ∈ S.J, ‖S.g i t‖ ≤ g) :
    S.A_val + (∑ i, ∑ j, (eVariationOn (gap S i j) S.J).toReal) ≤
      factor k * (size S + work S + S.N * g^4 * (S.t₁-S.t₀)) ∧
    oscillation S ≤ factor k * size S * work S + 2*g*S.A_val := by
  have y := size_nn S
  have w := work_nn S
  have p : 0 ≤ S.t₁-S.t₀ := sub_nonneg.mpr S.ht
  have n := S.hN
  have Y (i j : Fin k) (t : ℝ) (ht : t ∈ S.J) :
      ‖S.u i t - S.u j t‖ ≤ size S := (below S.u i j t).trans (size_le S ht)
  have F (i j : Fin k) (t : ℝ) (_ : t ∈ S.J) :
      ‖S.F i t - S.F j t‖ ≤ spread S.F t := below ..
  have d : (k:ℝ) ≤ factor k := by unfold factor; exact le_add_of_nonneg_left (by positivity)
  constructor
  · let B := size S + work S + S.N * g^4 * (S.t₁-S.t₀)
    have a : S.A_val ≤ (k:ℝ)^2 * B :=
      S.virial_A_bound y gp Y h (spread_int S.hF_int) F
    have bw : work S ≤ B := (le_add_of_nonneg_left y).trans (le_add_of_nonneg_right (by positivity))
    have bp := w.trans bw
    refine (add_le_add a ((all_gaps S).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left a zero_le_two) bw) (sq_nonneg (k:ℝ))))).trans ?_
    change (k:ℝ)^2*B + (k:ℝ)^2*(2*((k:ℝ)^2*B)+B) ≤ factor k * B
    unfold factor
    linarith only [mul_nonneg (Nat.cast_nonneg k (α:=ℝ)) bp]
  have z : S.t₀ ∈ S.J := left_mem_Icc.mpr S.ht
  refine csSup_le ⟨_,(S.t₀,S.t₀),⟨z,z⟩,rfl⟩ ?_
  rintro _ ⟨ab,⟨ha,hb⟩,rfl⟩
  exact (S.H_osc_bound y gp Y h (spread_int S.hF_int) F ha hb).trans
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d y) w) le_rfl)

end
end CoulombR12.ImpulseDetails
