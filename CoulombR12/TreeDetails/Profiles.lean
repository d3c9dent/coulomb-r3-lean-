import CoulombR12.TreeDetails.Terminal
import Mathlib.Data.Fintype.Perm

/-! Reading a permutation of the labelled vertices recovers both the layer and every order inside the layers. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open SimpleGraph
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m k r h : ℕ} {U z : ℝ}
set_option synthInstance.maxSize 8192

abbrev Class (V : Type) [Fintype V] (w : Fin 3 → ℕ) :=
  {c : Colors V // pop c = w}
abbrev Block (w : Fin 3 → ℕ) := Σ i, Fin (w i)
abbrev Order (w : Fin 3 → ℕ) := ∀ i, Equiv.Perm (Fin (w i))

variable {w : Fin 3 → ℕ}

def label (c : Class V w) (i : Fin 3) :
    {x // c.val x = i} ≃ Fin (w i) :=
  Fintype.equivFinOfCardEq (congrFun c.2 i)

def listing (p : Class V w × Order w) : V ≃ Block w :=
  (Equiv.sigmaFiberEquiv p.1.val).symm.trans
    (Equiv.sigmaCongrRight fun i => (label p.1 i).trans (p.2 i))

lemma listing_injective : Injective (listing (V:=V) (w:=w)) := by
  rintro ⟨c,a⟩ ⟨d,b⟩ e
  have h : c = d := by
    apply Subtype.ext
    funext x
    exact congrArg Sigma.fst (Equiv.congr_fun e x)
  subst d
  have ab : a = b := by
    funext i
    apply Equiv.ext
    intro y
    obtain ⟨⟨x,hx⟩,rfl⟩ := (label c i).surjective y
    subst i
    have t : (⟨c.val x, a (c.val x) (label c _ ⟨x,rfl⟩)⟩ : Block w) =
        ⟨c.val x, b (c.val x) (label c _ ⟨x,rfl⟩)⟩ :=
      Equiv.congr_fun e x
    exact Sigma.mk.inj_iff.mp t |>.2 |>.eq
  rw [ab]

theorem multiplicity (V : Type) [Fintype V] (w : Fin 3 → ℕ) :
    Fintype.card (Class V w) * ((w 0).factorial * (w 1).factorial * (w 2).factorial) ≤
      (Fintype.card V).factorial := by
  by_cases h : Nonempty (Class V w)
  · let c := Classical.choice h
    have e := listing (c,fun _ => Equiv.refl _)
    have t := Fintype.card_le_of_injective _ (listing_injective (V:=V) (w:=w))
    rw [Fintype.card_prod,Fintype.card_equiv e] at t
    simpa only [Order,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin,
      Fin.prod_univ_three,mul_assoc] using t
  have : IsEmpty (Class V w) := not_nonempty_iff.mp h
  simp

end
end CoulombR12.TreeDetails
