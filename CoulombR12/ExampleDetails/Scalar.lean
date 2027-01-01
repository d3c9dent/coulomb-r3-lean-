import CoulombR12.Angular.Monotone

/-! Simplicity of a positive scalar Dirichlet mode by the Wronskian identity. -/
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

open Angular (preserve)
variable {φ ψ u v' f : ℝ → ℝ}

/-- Scalar Dirichlet solutions including endpoint continuity of their derivatives. -/
structure Dirichlet (f φ u : ℝ → ℝ) (a b : ℝ) : Prop where
  lt : a < b
  cf : ContinuousOn φ (Icc a b)
  cu : ContinuousOn u (Icc a b)
  left : φ a = 0
  right : φ b = 0
  hp : ∀ t ∈ Ioo a b, HasDerivAt φ (u t) t
  hu : ∀ t ∈ Ioo a b, HasDerivAt u (f t * φ t) t

namespace Dirichlet

variable (h : Dirichlet f φ u a b) (g : Dirichlet f ψ v' a b)
include h g

lemma wronskian (ht : t ∈ Icc a b) :
    v' t * φ t - ψ t * u t = 0 := by
  let w (t : ℝ) := v' t * φ t - ψ t * u t
  have c : ContinuousOn w (Icc a b) := (g.cu.mul h.cf).sub (g.cf.mul h.cu)
  have d (t) (ht : t ∈ Ioo a b) : HasDerivAt w 0 t := by
    refine (((g.hu t ht).mul (h.hp t ht)).sub ((g.hp t ht).mul (h.hu t ht))).congr_deriv ?_
    ring
  have e : w t = w a := preserve ht.1 (c.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => d s ⟨hs.1,hs.2.trans_le ht.2⟩)
  exact e.trans (by simp [w,h.left,g.left])

lemma ratio (p : ∀ t ∈ Ioo a b, 0 < φ t) (ht : t ∈ Ioo a b)
    (hs : s ∈ Ioo a b) (l : s ≤ t) : ψ t / φ t = ψ s / φ s := by
  have sub : Icc s t ⊆ Ioo a b := fun _ i => ⟨hs.1.trans_le i.1,i.2.trans_lt ht.2⟩
  have d (r) (hr : r ∈ Ioo a b) : HasDerivAt (fun y => ψ y / φ y) 0 r := by
    refine ((g.hp r hr).div (h.hp r hr) (p r hr).ne').congr_deriv ?_
    rw [h.wronskian g (Ioo_subset_Icc_self hr),zero_div]
  exact preserve l (fun x hx => (d x (sub hx)).continuousAt.continuousWithinAt)
    (fun x hx => d x (sub (Ioo_subset_Icc_self hx)))

/-- Simplicity follows from constancy of the Wronskian and strict positivity.
This argument only divides in the open interval. -/
theorem simple (p : ∀ t ∈ Ioo a b, 0 < φ t) :
    ∃ c : ℝ, ∀ t ∈ Icc a b, ψ t = c * φ t := by
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr h.lt
  refine ⟨ψ s / φ s,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with e|e
  · rw [←e,h.left,g.left,mul_zero]
  rcases ht.2.eq_or_lt with j|j
  · rw [j,h.right,g.right,mul_zero]
  have m : t ∈ Ioo a b := ⟨e,j⟩
  exact (div_eq_iff (p t m).ne').mp ((le_total s t).elim (h.ratio g p m hs)
    (fun a => (h.ratio g p hs m a).symm))

end Dirichlet

end
end CoulombR12.ExampleDetails
