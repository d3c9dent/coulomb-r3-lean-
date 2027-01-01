import CoulombR12.LeafDetails.Stable

/-! Finite bounds for the number of realized records and their conditional continuations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TreeRecords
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

def Fits (P : α → Prop) (r : α → U) (C : ℝ) :=
  ∃ S : Finset U, (S.card:ℝ) ≤ C ∧ ∀ x, P x → r x ∈ S

theorem Fits.le (h : Fits P₀ r C) (l : C ≤ D) : Fits P₀ r D := by
  obtain ⟨S,s,w⟩ := h
  exact ⟨S,s.trans l,w⟩

theorem Fits.mono (h : Fits P₀ r C) (l : ∀ x, P₁ x → P₀ x) : Fits P₁ r C := by
  obtain ⟨S,s,w⟩ := h
  exact ⟨S,s,fun x h => w x (l x h)⟩

theorem Fits.map (h : Fits P₀ r C) (f : U → V) : Fits P₀ (fun x => f (r x)) C := by
  obtain ⟨S,s,w⟩ := h
  exact ⟨S.image f,(Nat.cast_le.mpr Finset.card_image_le).trans s,
    fun x h => Finset.mem_image_of_mem _ (w x h)⟩

theorem Fits.join (h : Fits P₀ r C) (dp : 0 ≤ D)
    (piece : ∀ u, Fits (fun x => P₀ x ∧ r x = u) w D) : Fits P₀ w (C*D) := by
  obtain ⟨S,s,h⟩ := h
  choose M m v using piece
  refine ⟨S.biUnion M,?_,fun x hx => Finset.mem_biUnion.mpr ⟨_,h x hx,v _ x ⟨hx,rfl⟩⟩⟩
  calc
    _ ≤ ((∑ u ∈ S, (M u).card:ℕ):ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
    _ = ∑ u ∈ S, ((M u).card:ℝ) := by simp
    _ ≤ ∑ _ ∈ S, D := Finset.sum_le_sum fun u _ => m u
    _ = (S.card:ℝ)*D := by simp
    _ ≤ C*D := mul_le_mul_of_nonneg_right s dp

theorem Fits.paired (h : Fits P₀ r C) (dp : 0 ≤ D)
    (piece : ∀ u, Fits (fun x => P₀ x ∧ r x = u) w D) :
    Fits P₀ (fun x => (r x,w x)) (C*D) := by
  refine h.join dp (fun u => ?_)
  obtain ⟨M,m,v⟩ := piece u
  refine ⟨M.image (fun z => (u,z)),(Nat.cast_le.mpr Finset.card_image_le).trans m,?_⟩
  rintro x ⟨a,b⟩
  exact Finset.mem_image.mpr ⟨w x,v x ⟨a,b⟩,Prod.ext b.symm rfl⟩

theorem vacant (dp : 0 ≤ D) (z : ¬ ∃ x, P₀ x) : Fits P₀ r D :=
  ⟨∅,by simpa using dp,fun x h => False.elim (z ⟨x,h⟩)⟩

end
end CoulombR12.TreeRecords
