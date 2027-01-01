import CoulombR12.ChoiceCount.Hosts
import CoulombR3.Section3.CountTheorem

/-! The total count at fixed edge and vertex counts, before the factorial estimate. -/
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

/-- Optional choice of an absolute vertex, two binary edge flags,
and two bin indices per distinguished edge. Default slots may be left unused. -/
abbrev Extra (g k L : ℕ) :=
  Fin (k+1) × (Fin k → Bool × Bool) ×
    (Fin g → Option (Fin L) × Option (Fin L))

lemma extra_card (g k L : ℕ) :
    Fintype.card (Extra g k L) = (k+1)*4^k*(L+1)^(2*g) := by
  simp only [Extra,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_option,Fintype.card_bool,pow_mul,sq,mul_assoc]

def amount (r : Coordinates.Range) (N n k L : ℕ) :=
  ∑ S ∈ groups N n,
    ∑ H ∈ hosts r N k (S : Set (Fin N)), Fintype.card (Record r H × Extra r.g k L)

def base (r : Coordinates.Range) := 2^r.g * coeff r
def degree (r : Coordinates.Range) := 2*r.g + specDegree r + 1


lemma label_free (V : Type) [Fintype V] :
    Nat.card (Trees V) ≤ Nat.card V ^ Nat.card V := by
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact card_trees V

lemma fixed_extra (r : Coordinates.Range) (k L : ℕ) (S : Set (Fin N)) (v : S.ncard = n) :
    ∑ H ∈ hosts r N k S, Fintype.card (Record r H × Extra r.g k L) ≤
      n^n * (base r * (k+1)^degree r * (L+1)^(2*r.g) * 256^k) := by
  have t : Fintype.card (Trees S) ≤ n^n := by
    rw [← Nat.card_eq_fintype_card,← v,← Nat.card_coe_set_eq]
    exact label_free S
  have eq : (∑ H ∈ hosts r N k S, Fintype.card (Record r H × Extra r.g k L)) =
      (∑ H ∈ hosts r N k S, Fintype.card (Record r H)) * Fintype.card (Extra r.g k L) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Fintype.card_prod _ _
  rw [eq]
  have step := fixed_set r k S
  have bound := Nat.mul_le_mul_right (2^r.g * coeff r * (k+1)^(2*r.g+specDegree r) * 64^k) t
  refine (Nat.mul_le_mul_right (Fintype.card (Extra r.g k L)) (step.trans bound)).trans_eq ?_
  rw [extra_card,base,degree,pow_succ,show (256:ℕ)^k = 64^k * 4^k by rw [←mul_pow];rfl]
  ring

lemma count (r : Coordinates.Range) (N n k L : ℕ) :
    amount r N n k L ≤
      (N.choose n * n^n) * (base r * (k+1)^degree r * (L+1)^(2*r.g) * 256^k) := by
  unfold amount
  have h (S : Finset (Fin N)) (a : S ∈ groups N n) :
      ∑ H ∈ hosts r N k (S : Set (Fin N)), Fintype.card (Record r H × Extra r.g k L) ≤
        n^n * (base r * (k+1)^degree r * (L+1)^(2*r.g) * 256^k) := by
    have v : (S : Set (Fin N)).ncard = n := by
      simpa using (Finset.mem_powersetCard.mp a).2
    exact fixed_extra r k L (S : Set (Fin N)) v
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const,smul_eq_mul,groups_card,← mul_assoc]

end
end CoulombR12.ChoiceCount
