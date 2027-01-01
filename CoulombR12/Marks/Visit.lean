import CoulombR12.Marks.Initial
import CoulombR12.Marks.Bulk

/-! Cost of converting a physical visit into a visit of the
independent reference flights. -/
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
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}

def major (cal : Calibration B) (β : ℝ) :=
  max (bulkTraceConst B β) (price cal.c cal.K2 cal.theta)

def budget (cal : Calibration B) (β : ℝ) :=
  1 + (constant B β + 2 * major cal β) * Real.exp B.L0

theorem major_pos (cal : Calibration B) (β : ℝ) : 0 < major cal β :=
  lt_of_lt_of_le (bulkTraceConst_pos B β) (le_max_left ..)

theorem budget_pos (cal : Calibration B) (β : ℝ) : 0 < budget cal β := by
  unfold budget
  positivity [const_pos B β,major_pos cal β]

structure Supply (cal : Calibration B) (β γ A C ψ N : ℝ) (n : ℕ) : Prop where
  pos : 0 < ψ
  base : Margin A C γ (ψ/2) N n
  room : budget cal β * N^(ψ/2) ≤ N^ψ

theorem supply (cal : Calibration B) (pp : 0 < ψ) (g : γ < ψ/2) (c : 0 ≤ C) (a : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Supply cal β γ A C ψ n n := by
  filter_upwards [margin (half_pos pp) g c a,tendsto_natCast_atTop_atTop.eventually
    (Repeat.power (show ψ/2 < ψ by linarith) (budget_pos cal β).le)] with n x y
  exact ⟨pp,x,y⟩

theorem Supply.visit (m : Supply cal β γ A C ψ P.N n)
    (H : Data B S w s P β γ A C Tbar) (adj : low e B.T Tbar A (ψ/2))
    (ht : t ∈ Icc 0 P.t₁)
    (rad : Repeat.radius e t ≤ wide P.N (ψ/2) e.initialScale)
    (imp : weighted (rate P e.left e.right) t ≤
      major cal β * wide P.N (ψ/2) e.initialScale) : touch B ψ e t := by
  have p := ((Real.rpow_pos_of_pos P.hN _).trans_le (H.trace m.base.nat e).1)
  have r := (H.signal_bound m.base e adj).trans (mul_le_mul_of_nonneg_left
    (split P.hN p (min_le_left ..)) (const_pos B β).le)
  have a := near_flights H.physical e ht
  refine ⟨⟨ht.1,ht.2.trans H.ht⟩,?_⟩
  rw [init H.physical,init H.physical]
  refine a.trans ((add_le_add rad (mul_le_mul_of_nonneg_right
    (add_le_add r (mul_le_mul_of_nonneg_left imp (by norm_num))) (Real.exp_pos _).le)).trans ?_)
  exact le_trans (le_of_eq (by unfold wide budget; ring))
    (mul_le_mul_of_nonneg_left m.room (radius_pos P.hN p).le)

theorem height_to_visit (np : 1 ≤ N) (q : 0 < Q) (p : 0 < ψ) (rp : 0 < r)
    (h : N^(-ψ/40) ≤ (N*r^2*Q)⁻¹) : r ≤ wide N (ψ/2) Q := by
  have n := zero_lt_one.trans_le np
  apply le_of_sq_le_sq _ (wide_pos n q).le
  rw [wide,mul_pow,radius_sq n q,← Real.rpow_mul_natCast n.le]
  have l : N*r^2*Q ≤ N^(ψ/40) := by
    rw [show -ψ/40 = -(ψ/40) by ring,Real.rpow_neg n.le] at h
    exact (inv_le_inv₀ (by positivity) (by positivity)).mp h
  have z := l.trans (Real.rpow_le_rpow_of_exponent_le np
    (show ψ/40 ≤ ψ/2*(2:ℕ) by norm_num; linarith))
  rw [le_inv_mul_iff₀ (by positivity)]
  exact (le_of_eq (by ring)).trans z

end Passages.Marks
end
end CoulombR12
