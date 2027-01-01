import CoulombR12.ChoiceCount.Mask

/-! Separate constant, polynomial and per-edge costs in finite cardinality calculations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChoiceCount
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Coordinates Coordinates.Range Coordinates.Replay
open FirstEquality Counting
variable {N n k m g J : ℕ} {H : Full N} {r : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.J

/-- Fixed parameters enter only the coefficient and polynomial degree.
The last argument before the type counts independent binary choices per edge. -/
def SizeAt (k c d b : ℕ) (X : Type) [Fintype X] :=
  Fintype.card X ≤ c*(k+1)^d*(2^k)^b

namespace SizeAt
variable {X Y : Type} [Fintype X] [Fintype Y] {c d b c' d' b' : ℕ}

lemma prod (x : SizeAt k c d b X) (y : SizeAt k c' d' b' Y) :
    SizeAt k (c*c') (d+d') (b+b') (X × Y) := by
  rw [SizeAt,Fintype.card_prod,pow_add,pow_add]
  exact (Nat.mul_le_mul x y).trans_eq (by ring)

lemma plus (x : SizeAt k c d 0 X) (y : SizeAt k c' d' 0 Y) :
    SizeAt k (c+c') (max d d') 0 (X ⊕ Y) := by
  simp only [SizeAt,Fintype.card_sum,pow_zero,mul_one,add_mul] at x y ⊢
  apply Nat.add_le_add
  · exact x.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
  exact y.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..)))

lemma opt (x : SizeAt k c d 0 X) : SizeAt k (c+1) d 0 (Option X) := by
  simp only [SizeAt,Fintype.card_option,pow_zero,mul_one,add_mul,one_mul] at x ⊢
  exact Nat.add_le_add x (Nat.one_le_pow _ _ (by omega))

lemma vec (x : SizeAt k c d 0 X) (a : ℕ) : SizeAt k (c^a) (d*a) 0 (Fin a → X) := by
  simp only [SizeAt,Fintype.card_fun,Fintype.card_fin,pow_zero,mul_one,pow_mul] at x ⊢
  rw [← mul_pow]
  exact Nat.pow_le_pow_left x _

lemma fin (c : ℕ) : SizeAt k c 0 0 (Fin c) := by simp [SizeAt]

lemma fixed (c : ℕ) : SizeAt k (2^c) 0 0 (Set (Fin c)) := by simp [SizeAt,Fintype.card_set]

lemma nodes (h : Fintype.card X ≤ k+1) : SizeAt k 1 1 0 X := by simpa [SizeAt] using h

lemma edges (h : Fintype.card X ≤ k+1) : SizeAt k 1 2 0 (Sym2 X) := by
  have v : Surjective (fun p : X × X => s(p.1,p.2)) := by
    intro e
    induction e using Sym2.ind with
    | _ a b => exact ⟨(a,b),rfl⟩
  have u := Fintype.card_le_of_surjective _ v
  rw [Fintype.card_prod] at u
  simpa [SizeAt,sq] using u.trans (Nat.mul_le_mul h h)

lemma bits (h : Fintype.card X ≤ k) : SizeAt k 1 0 1 (Set X) := by
  simpa [SizeAt,Fintype.card_set] using Nat.pow_le_pow_right (n:=2) (by decide) h

lemma roots (h : Fintype.card X ≤ k+1) : SizeAt k 2 0 1 (Set X) := by
  simpa [SizeAt,Fintype.card_set,pow_succ,mul_comm] using Nat.pow_le_pow_right (n:=2) (by decide) h

end SizeAt

end
end CoulombR12.ChoiceCount
