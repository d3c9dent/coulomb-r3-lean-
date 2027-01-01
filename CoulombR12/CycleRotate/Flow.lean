import CoulombR12.CycleRate.Tree

/-! Transport of the free phase to any vertex at fixed tree pins preserves Lebesgue measure. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleRotate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Returns CycleMotion CycleLocal
open Spread (Loop skim skim_m roundTrip Layout stem ringOf line)
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
    {a T C δ b d s : ℝ} {u v i j r : V} {l : 2 ≤ D.dist u v}
    {F : FlowData a T} {H : V → Force T} {K : Set PhasePoint}
    {h : Layout D I} {x y : I → RoughPin} {p q : PhasePoint} {z : Config I}

def invariance (f : PhasePoint → PhasePoint) :=
  MeasurePreserving f volume volume ∧ Bijective f

variable {f g : PhasePoint → PhasePoint}

lemma invariance.comp (a : invariance f) (b : invariance g) : invariance (f ∘ g) :=
  ⟨a.1.comp b.1,a.2.comp b.2⟩

def reverse (a : invariance f) : PhasePoint → PhasePoint :=
  (Equiv.ofBijective f a.2).symm

lemma undo (a : invariance f) (p : PhasePoint) : reverse a (f p) = p :=
  (Equiv.ofBijective f a.2).symm_apply_apply p

lemma redo (a : invariance f) (p : PhasePoint) : f (reverse a p) = p :=
  (Equiv.ofBijective f a.2).apply_symm_apply p

lemma invariance.inv (a : invariance f) : invariance (reverse a) := by
  let e := Equiv.ofBijective f a.2
  let g : PhasePoint ≃ᵐ PhasePoint := ⟨e,a.1.measurable,inv_m e a.1.measurable⟩
  exact ⟨MeasurePreserving.symm g a.1,e.symm.bijective⟩

lemma invariance.cancel (a : invariance f) (b : invariance (f ∘ g)) : invariance g := by
  have e : reverse a ∘ (f ∘ g) = g := funext (fun p => undo a _)
  exact e ▸ a.inv.comp b

lemma shift (p : PhasePoint) : invariance (p + ·) := by
  refine ⟨(measurePreserving_add_left volume p.1).prod (measurePreserving_add_left volume p.2),
    fun x y h => add_left_cancel h,?_⟩
  exact fun y => ⟨y-p,add_sub_cancel _ _⟩

def point (h : Layout D I) (F : FlowData a T) (H : V → Force T)
    (x : I → RoughPin) (i : V) (p : PhasePoint) := initial h F H (x,p) i

lemma root_eq (p : PhasePoint) :
    orbit F.toDensity (H h.root) (h.stamp fun i => (x i).1) (point h F H x h.root p) = p :=
  (at_root h F H _ _).symm.trans (congrArg Prod.snd (observe h F H (x,p)))

lemma relative (i : I) :
    orbit F.toDensity (H (h.index i)) (x i).1 (point h F H x (h.index i) p) -
    orbit F.toDensity (H (stem h.tree h.root h.root (h.index i))) (x i).1
      (point h F H x (stem h.tree h.root h.root (h.index i)) p) = (x i).2 :=
  (at_index h F H (fun i => (x i).1) _ i).symm.trans
    (congrFun (congrArg Prod.fst (observe h F H (x,p))) i)

lemma mp (h : Layout D I) (F : FlowData a T) (H : V → Force T) (x : I → RoughPin) (i : V) :
    invariance (point h F H x i) := by
  induction i using WellFounded.induction (measure (D.dist h.root)).wf with
  | h i ih =>
    by_cases r : i = h.root
    · subst i
      apply invariance.cancel (forward F (H h.root) (h.stamp fun i => (x i).1))
      rw [show orbit F.toDensity (H h.root) (h.stamp fun i => (x i).1) ∘
          point h F H x h.root = id from funext root_eq]
      exact ⟨MeasurePreserving.id _,bijective_id⟩
    obtain ⟨j,e⟩ := h.index.surjective ⟨i,r⟩
    rw [←show (h.index j).val = i from congrArg Subtype.val e]
    let k := stem h.tree h.root h.root (h.index j)
    have d : D.dist h.root k < D.dist h.root i := by
      dsimp only [k]
      rw [e]
      have g := Spread.far_pos h.tree r
      rw [Spread.first_stem g]
      have a := (treeParent_spec D h.tree h.root i g).2
      omega
    apply invariance.cancel (forward F (H (h.index j)) (x j).1)
    have a : orbit F.toDensity (H (h.index j)) (x j).1 ∘ point h F H x (h.index j) =
        ((x j).2 + ·) ∘ (orbit F.toDensity (H k) (x j).1 ∘ point h F H x k) :=
      funext fun _ => sub_eq_iff_eq_add.mp (relative j)
    rw [a]
    exact (shift _).comp (invariance.comp (forward ..) (ih k d))

end
end CoulombR12.CycleRotate
