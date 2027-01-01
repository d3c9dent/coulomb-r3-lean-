import CoulombR12.TraversalDetails.Fixed
import CoulombR12.TraversalDetails.Build
import CoulombR3.Section1.NetAllClasses

/-! Count the labels, classes, tree shapes and endpoint records together, including trees of every smaller size. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RecordCover
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}
open TreeRecords
variable {M : TestGroup k → Prop} {T T' : DyadicTree}
open TraversalDetails
variable {J : ℕ}

abbrev Shape (J : ℕ) := {T : DyadicTree // T.leaves ≤ J}

def encode (T : Shape J) := codeOfTree T.val J T.property

theorem unique_shape : Injective (@encode J) :=
  fun _ _ h => Subtype.ext (tree_eq_of_code_eq _ _ h)

local instance shapes (J : ℕ) : Fintype (Shape J) := Fintype.ofInjective _ unique_shape

abbrev Tags (n k J : ℕ) := (Fin k → Fin n) × (Fin k → Fin k) × Shape J

abbrev Book (n k J : ℕ) := Tags n k J × Logbook k

theorem tag_count (n k J : ℕ) :

    (Fintype.card (Tags n k J):ℝ) ≤
      (n:ℝ)^k*((k:ℝ)^k*((J:ℝ)*2^(2*J))) := by

  have card := Fintype.card_le_of_injective (@encode J) unique_shape
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at card
  change (Fintype.card (Tags n k J):ℝ) ≤ _
  unfold Tags
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have t : (Fintype.card (Shape J):ℝ) ≤ (J:ℝ)*2^(2*J) := by exact_mod_cast card
  gcongr

def budget (k n J : ℕ) (A C L : ℝ) :=
  (n:ℝ)^k*((k:ℝ)^k*((J:ℝ)*2^(2*J))) * (initial k A n * (choices k C L)^(4*J))

def admissible (B : VlasovBackground) (s b δ C : ℝ) (e : Book n k J) (X : TestGroup k) :=
  IsNetGroup B.E B.L0 B.C0 B.Emax b n s (fun i => (e.1.2.1 i : ℕ)) X ∧
  legal s n δ C X e.1.2.2.1 0 0 ∧ logbook s n b X e.1.2.2.1 0 0 = e.2

theorem all_books (B : VlasovBackground) (hk : 0 < k) (np : 1 ≤ (n:ℝ)) (nb : (n:ℝ)⁻¹ ≤ b)
    (sn : 0 ≤ s) (cp : 0 ≤ C) (du : δ ≤ 1) (J : ℕ) :
    ∃ W : Finset (Book n k J), (W.card:ℝ) ≤ budget k n J B.C0 C B.L0 ∧
      ∀ e X, admissible B s b δ C e X → e ∈ W := by

  choose sets nr cover using fun a : Tags n k J =>
    fixed B (fun i => (a.2.1 i:ℕ)) hk np nb sn cp du a.2.2.1
  let F := fun a : Tags n k J => (sets a).image (fun u => (a,u))
  have ap : 0 < B.C0 := zero_lt_one.trans_le B.hC0
  have init : 0 ≤ initial k B.C0 n := by unfold initial; positivity
  have one := choices_one k C B.L0
  have pieces : ∀ a, ((F a).card:ℝ) ≤ initial k B.C0 n * (choices k C B.L0)^(4*J) := by
    intro a
    refine (Nat.cast_le.mpr Finset.card_image_le).trans ((nr a).trans ?_)
    have h := a.2.2.2
    gcongr
    omega
  refine ⟨Finset.univ.biUnion F,?_,?_⟩
  · calc
      _ ≤ ((∑ a, (F a).card:ℕ):ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
      _ = ∑ a, ((F a).card:ℝ) := by simp
      _ ≤ ∑ _a : Tags n k J, initial k B.C0 n * (choices k C B.L0)^(4*J) :=
        Finset.sum_le_sum (fun a _ => pieces a)
      _ = (Fintype.card (Tags n k J):ℝ) * (initial k B.C0 n * (choices k C B.L0)^(4*J)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (tag_count n k J)
        (mul_nonneg init (pow_nonneg (zero_le_one.trans one) _))
  · rintro ⟨a,w⟩ X ⟨x,y,h⟩
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨_,cover a X x y,Prod.ext rfl h⟩⟩

end
end CoulombR12.RecordCover
