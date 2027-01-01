import CoulombR12.Marks.Incoming

/-! Bulk and trace errors at an arbitrary exponent d. The same
inequalities will be used at v₀ and βᵣ. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {d H W : ℝ}

def raw (N d : ℝ) := N^(-(1/2:ℝ)+d)
def wide (N d Q : ℝ) := radius N Q * N^d
def error (C γ : ℝ) (n : ℕ) := C * probeLog n * Real.sqrt (probeH n) * bulkRho n γ 1

theorem radius_pos (n : 0 < N) (q : 0 < Q) : 0 < radius N Q := by
  unfold radius; positivity

theorem wide_pos (n : 0 < N) (q : 0 < Q) : 0 < wide N d Q :=
  mul_pos (radius_pos n q) (Real.rpow_pos_of_pos n _)

theorem raw_sq (n : 0 < N) : raw N d ^ 2 = N^d*N^d/N := by
  unfold raw
  rw [← Real.rpow_mul_natCast n.le,← Real.rpow_add n,← Real.rpow_sub_one n.ne']
  norm_num
  ring_nf

theorem split (n : 0 < N) (q : 0 < Q) (u : Q ≤ 1) : raw N d ≤ wide N d Q := by
  have a := Real.sqrt_pos.mpr q
  have b := Real.sqrt_le_one.mpr u
  unfold raw wide radius
  rw [Real.rpow_add n,Real.rpow_neg n.le,← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right (le_div_self (by positivity) a b) (by positivity)

structure Margin (A C γ d N : ℝ) (n : ℕ) : Prop where
  three : 3 ≤ N
  num : N = n
  log : A * Real.log N ≤ N^d
  rem : 2 * error C γ n ≤ raw N d

theorem margin (da : 0 < d) (hd : γ < d) (ca : 0 ≤ C) (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Margin A C γ d n n := by
  filter_upwards [Individual.probe_remainder ca hd zero_lt_one,
    tendsto_natCast_atTop_atTop.eventually (eventually_log_lt_power da ha),
    eventually_ge_atTop (3:ℕ)] with n e j m
  exact ⟨by exact_mod_cast m,rfl,j.le,by simpa only [one_mul,error,raw] using e⟩

namespace Margin
variable (F : Margin A C γ d N n)
include F

theorem np : 0 < N := by linarith [F.three]
theorem nat : 3 ≤ n := by exact_mod_cast (F.three.trans_eq F.num : 3 ≤ (n:ℝ))

theorem small (w : W ≤ N^d) (a : 0 < A) :
    Real.sqrt (A * Real.log N * W / N) ≤ raw N d := by
  have h := F.np
  rw [Real.sqrt_le_iff,raw_sq h]
  have p := (mul_pos a (log_pos_of_three_le F.three)).le
  exact ⟨Real.rpow_pos_of_pos h _ |>.le,div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left w p).trans (mul_le_mul_of_nonneg_right F.log
      (Real.rpow_pos_of_pos h _).le)) h.le⟩

theorem trace (w : Q * W ≤ N^d) (a : 0 < A) (qp : 0 < Q) :
    Real.sqrt (A * Real.log N * W / N) ≤ wide N d Q := by
  have h := F.np
  have l := (Real.sqrt_le_iff.mp (F.small w a)).2
  rw [raw_sq h] at l
  apply Real.sqrt_le_iff.mpr
  refine ⟨(wide_pos h qp).le,?_⟩
  rw [wide,mul_pow,radius_sq h qp]
  field_simp at l ⊢
  nlinarith only [l]

end Margin
end Passages.Marks
end
end CoulombR12
