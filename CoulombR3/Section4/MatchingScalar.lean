import CoulombR3.Section4.MatchingTree
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Matching
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Type} [Fintype I] {A : X → I} {D' : Y → I}
    {q : Measure (X × Y)}


def fraction (R x : ℝ) := max 0 (min (3/4) ((x+2*R)/(4*R)))

lemma frac_le (R x : ℝ) : 0 ≤ fraction R x ∧ fraction R x < 1 :=
  ⟨le_max_left ..,max_lt zero_lt_one ((min_le_left _ _).trans_lt (by norm_num))⟩

lemma frac_eq (h : 0 < R) (u : |s| ≤ R) : fraction R s = (s+2*R)/(4*R) := by
  obtain ⟨l,a⟩ := abs_le.mp u
  unfold fraction
  rw [min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith)),
    max_eq_right (div_nonneg (by linarith) (by positivity))]

def digit (R : ℝ) (j : ℕ) (t : ℝ) : Fin (2^j) :=
  ⟨⌊(2:ℝ)^j * fraction R t⌋₊,by
    have u := frac_le R t
    rw [Nat.floor_lt (mul_nonneg (by positivity) u.1)]
    push_cast
    exact mul_lt_of_lt_one_right (by positivity) u.2⟩

lemma digit_meas (R : ℝ) (j : ℕ) : Measurable (digit R j) := by
  let g : ℕ → Fin (2^j) := fun m => ⟨m % 2^j,Nat.mod_lt _ (by positivity)⟩
  have v : Measurable (fun t => ⌊(2:ℝ)^j * fraction R t⌋₊) := by
    apply Measurable.nat_floor
    unfold fraction
    fun_prop
  convert (measurable_of_countable g).comp v using 1
  funext x
  exact Fin.ext (Nat.mod_eq_of_lt (digit R j x).isLt).symm

lemma digit_father (R t : ℝ) (h : j ≤ m) :
    (digit R j t).val = (digit R m t).val / 2^(m-j) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  unfold digit
  simp only [←Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

lemma digit_reduce (h : j ≤ m) (e : digit R m s = digit R m t) :
    digit R j s = digit R j t := by
  apply Fin.ext
  rw [digit_father R s h,digit_father R t h,e]

lemma digit_size (h : 0 < R) (a : |s| ≤ R) (b : |t| ≤ R)
    (e : digit R j s = digit R j t) : |s-t| ≤ 4*R/2^j := by
  have f : |(2:ℝ)^j*fraction R s-2^j*fraction R t| ≤ 1 := by
    have a₁ := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^j) (frac_le R s).1)
    have a₂ := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^j) (frac_le R t).1)
    have b₁ := Nat.lt_floor_add_one ((2:ℝ)^j*fraction R s)
    have b₂ := Nat.lt_floor_add_one ((2:ℝ)^j*fraction R t)
    have eq : ⌊(2:ℝ)^j*fraction R s⌋₊ = ⌊(2:ℝ)^j*fraction R t⌋₊ := congrArg Fin.val e
    rw [eq] at a₁ b₁
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [frac_eq h a,frac_eq h b,←mul_sub,←sub_div,add_sub_add_right_eq_sub,
    abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^j),abs_div,abs_of_pos (by positivity : (0:ℝ) < 4*R)] at f
  field_simp at f ⊢
  linarith

end
end CoulombR3.Section4.Matching
