import CoulombR12.JacobianDetails.Insertion
import CoulombR3.Section3.CoordinatesDelay

/-! Implement a vector force on an edge using precisely its six scalar rows. The old part vanishes at its diagonal impulse. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OrdinaryDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open JacobianDetails
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {P η X Y r : ℝ}
    {p q : V} {F : Path a (Op R3)} {k f h : ℝ → ℝ} {t u K m c : ℝ}

def two (p q : V) (f : ℝ → ℝ) : Remainder V :=
  fun t i _ => (if i = p then f t else 0) + (if i = q then f t else 0)

lemma two_sum (p q : V) (f : ℝ → ℝ) : sumRow (two p q f) = fun t => 6*f t := by
  funext t
  unfold sumRow two
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib]
  ring

lemma two_nn (p q : V) (hf : 0 ≤ f t) (j : V) (d : Fin 3) : 0 ≤ two p q f t j d :=
  add_nonneg (ite_nonneg hf le_rfl) (ite_nonneg hf le_rfl)

lemma two_bound {z : ℝ → State n} {t : ℝ} (j : V) (d : Fin 3)
    (hz : ‖curve ha F t (diff (z t) p q)‖ ≤ f t + Y*h t) :
    |entry ha (pair p q F) z t j d| ≤ two p q f t j d + Y*two p q h t j d := by
  unfold entry
  apply (abs_real_inner_le_norm ..).trans
  rw [basis.orthonormal.1,one_mul]
  change ‖pair p q F j (projIcc 0 a ha t) (z t)‖ ≤ _
  rw [pair_val]
  apply (norm_sub_le _ _).trans
  have step (i : V) :
      ‖if j = i then F (projIcc 0 a ha t) (diff (z t) p q) else 0‖ ≤
        (if j = i then f t else 0) + Y*(if j = i then h t else 0) := by
    by_cases hji : j = i
    · simp only [hji,ite_true]
      exact hz
    simp [hji]
  exact (add_le_add (step p) (step q)).trans_eq (by unfold two;ring)

def leading (p q : V) (f : ℝ → ℝ) (u : ℝ) (i : V) (t : ℝ) :=
  if t = u ∧ (i = p ∨ i = q) then 0 else f t

lemma leading_eq (p q : V) (f : ℝ → ℝ) (u : ℝ) (i : V) (a : ℝ) :
    leading p q f u i =ᵐ[volume.restrict (Icc 0 a)] f := by
  have n : ∀ᵐ t : ℝ ∂volume, t ≠ u := by
    simp [ae_iff]
  filter_upwards [ae_restrict_of_ae n] with t ht
  simp [leading,ht]

end
end CoulombR12.OrdinaryDetails
