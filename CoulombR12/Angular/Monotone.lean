import CoulombR12.Radial.Bound
import CoulombR12.Shooting.Jacobi

/-! One-variable comparison, with an optional change of sign at an endpoint. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Angular
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Isometries (Invariant)
open Radial (coeff mass nonneg unit profile)
variable {I : Initial} {X V : ℝ → R3} {f g : ℝ → ℝ}
set_option synthInstance.maxSize 8192

lemma increase (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, ∃ p, HasDerivAt f p s ∧ 0 ≤ p) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc ?_ ?_
  · rw [interior_Icc]
    intro s hs
    obtain ⟨_,d,_⟩ := hd s hs
    exact d.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro s hs
  obtain ⟨p,d,k⟩ := hd s hs
  rwa [d.deriv]

lemma decrease (le : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, ∃ p, HasDerivAt f p s ∧ p ≤ 0) :
    f b ≤ f a := by
  have m : MonotoneOn (-f) (Icc a b) := by
    apply increase hc.neg
    intro s hs
    obtain ⟨p,d,k⟩ := hd s hs
    exact ⟨-p,d.neg,neg_nonneg.mpr k⟩
  exact neg_le_neg_iff.mp (m (left_mem_Icc.mpr le) (right_mem_Icc.mpr le) le)

lemma preserve (le : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) : f b = f a :=
  le_antisymm (decrease le hc fun s hs => ⟨0,hd s hs,le_rfl⟩)
    (increase hc (fun s hs => ⟨0,hd s hs,le_rfl⟩) (left_mem_Icc.mpr le) (right_mem_Icc.mpr le) le)

lemma split (le : a ≤ b) (hc : ContinuousOn f (Icc a b)) (m : MonotoneOn f (Icc a b)) :
    ∃ c ∈ Icc a b, (∀ s ∈ Ioo a c, f s ≤ 0) ∧ ∀ s ∈ Ioo c b, 0 ≤ f s := by
  have i := left_mem_Icc.mpr le
  have j := right_mem_Icc.mpr le
  by_cases q : 0 ≤ f a
  · exact ⟨a,i,fun _ k => False.elim ((lt_asymm k.1 k.2)),fun _ k =>
      q.trans (m i (Ioo_subset_Icc_self k) k.1.le)⟩
  by_cases u : f b ≤ 0
  · exact ⟨b,j,fun _ k => (m (Ioo_subset_Icc_self k) j k.2.le).trans u,
      fun _ k => False.elim (lt_asymm k.1 k.2)⟩
  obtain ⟨c,k,e⟩ := intermediate_value_Icc le hc (show (0:ℝ) ∈ Icc (f a) (f b) from
    ⟨(lt_of_not_ge q).le,(lt_of_not_ge u).le⟩)
  exact ⟨c,k,fun _ h => (m ⟨h.1.le,h.2.le.trans k.2⟩ k h.2.le).trans_eq e,
    fun _ h => e.symm.trans_le (m k ⟨k.1.trans h.1.le,h.2.le⟩ h.1.le)⟩

end
end CoulombR12.Angular
