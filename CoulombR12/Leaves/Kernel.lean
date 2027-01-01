import CoulombR3.Section3.StartTree

/-! A two-point kernel, which may depend on both absolute initial
phases. The ordinary ATG leaf integral is generalized so that the
eligibility check on an adjacent parent is local to the kernel. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open SimpleGraph Counting
namespace CoulombR12.Leaves
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {μ : Measure PhasePoint} [IsProbabilityMeasure μ]
abbrev Pair := PhasePoint × PhasePoint
abbrev iid (μ : Measure PhasePoint) (I : Type) [Fintype I] := Measure.pi (fun _ : I => μ)

def pairs {α : Type} (f : Pair → α) (even : ∀ x y, f (x,y) = f (y,x))
    (u : I → PhasePoint) : Sym2 I → α :=
  Sym2.lift ⟨fun x y => f (u y,u x),fun x y => even (u y) (u x)⟩

omit [Fintype I] in
lemma pairs_eq {α : Type} {f : Pair → α} (e : ∀ x y, f (x,y) = f (y,x))
    (u : I → PhasePoint) (x y : I) : pairs f e u s(x,y) = f (u y,u x) := rfl

omit [Fintype I] in
lemma pairs_meas {α : Type} [MeasurableSpace α] {f : Pair → α} (hf : Measurable f)
    (e : ∀ x y, f (x,y) = f (y,x)) (w : Sym2 I) : Measurable fun u => pairs f e u w := by
  induction w using Sym2.ind with
  | _ x y => exact hf.comp ((measurable_pi_apply y).prodMk (measurable_pi_apply x))

structure Kernel (μ : Measure PhasePoint) where
  f : Pair → ℝ≥0∞
  even : ∀ x y, f (x,y) = f (y,x)
  meas : Measurable f
  price : ℝ≥0∞
  one : ∀ x : PhasePoint, (∫⁻ y, f (y,x) ∂μ) ≤ price

namespace Kernel
variable (g : Kernel μ)

lemma leaf {i j : I} (ne : i ≠ j) {q : (I → PhasePoint) → ℝ≥0∞} (m : Measurable q)
    (eq : ∀ x a, q (update x i a) = q x) :
    (∫⁻ x, g.f (x i,x j) * q x ∂iid μ I) ≤ g.price * ∫⁻ x, q x ∂iid μ I := by
  rw [←lintegral_const_mul _ m]
  have p : Measurable fun x : I → PhasePoint => g.f (x i,x j) :=
    g.meas.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  apply lintegral_le_of_lmarginal_le (μ:=fun _ : I => μ) {i}
    (p.mul m) (m.const_mul _)
  rw [lmarginal_singleton,lmarginal_singleton]
  intro x
  simp only [Pi.mul_apply,update_self,update_of_ne ne.symm,eq]
  have me : Measurable fun y => g.f (y,x j) := g.meas.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const _ me,lintegral_const,measure_univ,mul_one]
  exact mul_le_mul_left (g.one _) _

def product (l : V ↪ I) (S : Finset (Sym2 V)) (x : I → PhasePoint) :=
  ∏ e ∈ S, pairs g.f g.even (x ∘ l) e

omit [Fintype I] [Fintype V] [IsProbabilityMeasure μ] in
lemma product_meas (l : V ↪ I) (S : Finset (Sym2 V)) : Measurable (g.product l S) := by
  refine Finset.measurable_prod (f:=fun e x => pairs g.f g.even (x ∘ l) e) S ?_
  intro e _
  exact (pairs_meas g.meas g.even e).comp
    (show Measurable (fun x : I → PhasePoint => x ∘ l) by fun_prop)

omit [Fintype I] [Fintype V] [IsProbabilityMeasure μ] in
lemma product_update (l : V ↪ I) (S : Finset (Sym2 V)) (i : V)
    (none : ∀ e ∈ S, i ∉ e) (x : I → PhasePoint) (a : PhasePoint) :
    g.product l S (update x (l i) a) = g.product l S x := by
  apply Finset.prod_congr rfl
  intro e he
  have h := none e he
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.mem_iff,not_or] at h
    simp [pairs_eq,update_of_ne (l.injective.ne (Ne.symm h.1)),update_of_ne (l.injective.ne (Ne.symm h.2))]

omit [Fintype V] in
lemma peel (l : V ↪ I) {S : Finset (Sym2 V)} {i j : V} (ne : i ≠ j) (mem : s(j,i) ∈ S)
    (none : ∀ e ∈ S.erase s(j,i), i ∉ e) :
    (∫⁻ x, g.product l S x ∂iid μ I) ≤
    g.price * ∫⁻ x, g.product l (S.erase s(j,i)) x ∂iid μ I := by
  have h := g.leaf (l.injective.ne ne) (g.product_meas l (S.erase s(j,i)))
    (g.product_update l _ i none)
  refine le_trans (le_of_eq (lintegral_congr ?_)) h
  intro x
  exact (Finset.mul_prod_erase _ _ mem).symm

theorem integrate (l : V ↪ I) (tr : D.IsTree)
    (S : Finset (Sym2 V)) (sub : S ⊆ D.edgeFinset) :
    (∫⁻ x, g.product l S x ∂iid μ I) ≤ g.price ^ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp [product]
  obtain ⟨i,j,n,m,a⟩ := Start.choose_leaf tr sub ne
  refine (g.peel l n m a).trans ?_
  have u := ih _ (Finset.erase_ssubset m) ((Finset.erase_subset _ _).trans sub)
  refine (mul_le_mul_right u g.price).trans ?_
  rw [←pow_succ',Finset.card_erase_add_one m]

end Kernel

end
end CoulombR12.Leaves
