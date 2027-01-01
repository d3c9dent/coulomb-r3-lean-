import CoulombR12.JacobianDetails.Norm

/-! Scalar row bounds and the resulting one-norm bound on each force column. The functions p and h are uniform over input times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.JacobianDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V} {P η X Y r : ℝ}

abbrev Lead (V : Set (Fin n)) := ℝ → V → Fin 3 → ℝ → V → Fin 3 → ℝ
abbrev Remainder (V : Set (Fin n)) := ℝ → V → Fin 3 → ℝ

def sumRow (h : Remainder V) (t : ℝ) := ∑ j, ∑ d, h t j d

/-- The first three arguments of p are the input time, label and
scalar direction. The last three index the observed acceleration.
Only the integral of the common remainder is paid on the diagonal. -/
structure Rows (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (g : Force a V)
    (P η Y : ℝ) (p : Lead V) (h : Remainder V) : Prop where
  lead : ∀ u, L.off a u → ∀ i k, ∀ t, L.off a t → ∀ j d, 0 ≤ p u i k t j d
  rem : ∀ t, L.off a t → ∀ j d, 0 ≤ h t j d
  bound : ∀ u, L.off a u → ∀ i k, ∀ t, L.off a t → ∀ j d,
    |entry ha g (L.column ha A u i (basis k)) t j d| ≤ p u i k t j d + Y*h t j d
  silent : ∀ t, L.off a t → ∀ i k, p t i k t i k = 0
  p_int : ∀ u, L.off a u → ∀ i k, IntegrableOn (sumRow (p u i k)) (Icc 0 a)
  p_le : ∀ u, L.off a u → ∀ i k, (∫ t in Icc 0 a, sumRow (p u i k) t) ≤ P
  h_int : IntegrableOn (sumRow h) (Icc 0 a)
  h_le : (∫ t in Icc 0 a, sumRow h t) ≤ η

def Estimate (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (g : Force a V)
    (P η Y : ℝ) : Prop := ∃ p h, Rows L ha A g P η Y p h

variable {p : Lead V} {h : Remainder V}

theorem Rows.column (s : Rows L ha A g P η Y p h) (hy : 0 ≤ Y)
    (u : ℝ) (hu : L.off a u) (i : V) (k : Fin 3) :
    (∫ t in Icc 0 a, total ha g (L.column ha A u i (basis k)) t) ≤ P+η*Y := by
  have z := total_int ha g (L.green_int_time ha A u (fire i (basis k)))
  have v := s.p_int u hu i k
  have w := s.h_int.const_mul Y
  apply (integral_mono_ae z (v.add w) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add v w,integral_const_mul,mul_comm η]
    exact add_le_add (s.p_le u hu i k) (mul_le_mul_of_nonneg_left s.h_le hy)
  filter_upwards [L.off_ae] with t ht
  change total ha g (L.column ha A u i (basis k)) t ≤ sumRow (p u i k) t + Y*sumRow h t
  simp only [total,sumRow,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun d _ => s.bound u hu i k t ht j d

end
end CoulombR12.JacobianDetails
