import CoulombR12.ExampleDetails.Vector

/-! On an interval without interior zeros a scalar vector equation with zero endpoints gives a single fixed direction and a strictly positive amplitude. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExampleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move Density.J selfField
set_option synthInstance.maxSize 8192

variable {X V : ℝ → R3} {f : ℝ → ℝ}

def direction (X : ℝ → R3) (s : ℝ) := ‖X s‖⁻¹ • X s

structure Mode (X V : ℝ → R3) (f : ℝ → ℝ) (a b : ℝ) : Prop where
  lt : a < b
  x : ContinuousOn X (Icc a b)
  v : ContinuousOn V (Icc a b)
  start : X a = 0
  finish : X b = 0
  dx : ∀ t ∈ Ioo a b, HasDerivAt X (V t) t
  dv : ∀ t ∈ Ioo a b, HasDerivAt V (f t • X t) t
  nz : ∀ t ∈ Ioo a b, X t ≠ 0

namespace Mode

variable (g : Mode X V f a b)
include g

lemma fixed (ht : t ∈ Ioo a b) : HasDerivAt (direction X) 0 t := by
  have l : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2.le
  have r : Ioo a t ⊆ Ioo a b := fun _ v => ⟨v.1,v.2.trans ht.2⟩
  have e := transport (f:=f) ht.1.le g.start (g.x.mono l) (g.v.mono l)
    (fun _ k => g.dx _ (r k)) (fun _ k => g.dv _ (r k)) (X t)
  rw [real_inner_self_eq_norm_sq] at e
  exact derivative_normal (g.dx _ ht) (norm_pos_iff.mpr (g.nz _ ht)) e

lemma half (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (l : s ≤ t) :
    direction X t = direction X s := by
  have h : Icc s t ⊆ Ioo a b := fun _ k => ⟨hs.1.trans_le k.1,k.2.trans_lt ht.2⟩
  exact vector_constant l (fun u hu => (g.fixed (h hu)).continuousAt.continuousWithinAt)
    (fun _ i => g.fixed (h (Ioo_subset_Icc_self i)))

lemma positive_line :
    ∃ e : R3, ‖e‖ = 1 ∧
      (∀ t ∈ Icc a b, X t = ‖X t‖ • e) ∧
      ∀ t ∈ Ioo a b, 0 < ⟪X t,e⟫ := by
  obtain ⟨q,hq⟩ := nonempty_Ioo.mpr g.lt
  let e := direction X q
  have y : ‖e‖ = 1 := by
    rw [show e = ‖X q‖⁻¹ • X q from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (g.nz _ hq))]
  have p (t) (ht : t ∈ Ioo a b) : X t = ‖X t‖ • e := by
    have u : direction X t = e :=
      (le_total q t).elim (g.half hq ht) (fun z => (g.half ht hq z).symm)
    rw [←u,direction,smul_inv_smul₀ (norm_ne_zero_iff.mpr (g.nz _ ht))]
  refine ⟨e,y,?_,?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with l|l
    · rw [←l,g.start,norm_zero,zero_smul]
    rcases ht.2.eq_or_lt with r|r
    · rw [r,g.finish,norm_zero,zero_smul]
    exact p t ⟨l,r⟩
  intro t ht
  rw [p t ht,real_inner_smul_left,real_inner_self_eq_norm_sq,y,one_pow,mul_one]
  exact norm_pos_iff.mpr (g.nz _ ht)

end Mode

end
end CoulombR12.ExampleDetails
