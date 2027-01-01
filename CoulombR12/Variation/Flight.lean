import CoulombR12.Directional.Close
import CoulombR12.Shooting.Jacobi

/-! The two comparison problems in a common variational formulation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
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
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

/-- Common comparison for a Jacobi field and a finite difference of two
trajectories. The last inequality allows arbitrary translations of the trial. -/
structure Flight (P : Density T) (f u j : ℝ → R3) (a b : ℝ) : Prop where
  ha : 0 ≤ a
  lt : a < b
  hb : b ≤ T
  start : f a = 0
  df : ∀ t ∈ Icc a b, HasDerivWithinAt f (u t) (Icc a b) t
  du : ∀ t ∈ Icc a b, HasDerivWithinAt u (j t) (Icc a b) t
  cj : ContinuousOn j (Icc a b)
  hi : ‖u b‖ ≤ growth P * ‖u a‖
  lo : ‖u a‖ ≤ growth P * max ‖f b‖ ‖u b‖
  adverse : ∀ t ∈ Icc a b, ∀ w : R3,
    m P t (f t + w) ≤ ⟪f t + (2:ℝ) • w,j t⟫ + P.M*‖w‖^2

namespace Flight
variable (F : Flight P f u j a b)
include F

lemma cf : ContinuousOn f (Icc a b) := fun t ht => (F.df t ht).continuousWithinAt
lemma cu : ContinuousOn u (Icc a b) := fun t ht => (F.du t ht).continuousWithinAt
lemma ft (ht : t ∈ Ioo a b) : HasDerivAt f (u t) t :=
  (F.df _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
lemma ut (ht : t ∈ Ioo a b) : HasDerivAt u (j t) t :=
  (F.du _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
lemma arc : Arc f u a b := Arc.smooth F.lt.le F.cf F.cu (fun _ => F.ft)
lemma key (ht : t ∈ Icc a b) : m P t (f t) ≤ ⟪f t,j t⟫ := by simpa using F.adverse t ht 0

lemma total : (∫ t in a..b, (‖u t‖^2 + ⟪f t,j t⟫)) = ⟪f b,u b⟫ := by
  have c : ContinuousOn (fun t => ‖u t‖^2 + ⟪f t,j t⟫) (Icc a b) :=
    (F.cu.norm.pow 2).add (F.cf.inner F.cj)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le F.lt.le
    (F.cf.inner F.cu) ?_ (c.intervalIntegrable_of_Icc F.lt.le)).trans ?_
  · intro t ht
    simpa only [real_inner_self_eq_norm_sq,add_comm] using (F.ft ht).inner ℝ (F.ut ht)
  · simp [F.start]

end Flight

end
end CoulombR12.Variation
