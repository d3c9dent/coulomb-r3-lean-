import CoulombR12.Marks.Unmarked

/-! The possible birth jump. At any prefix ending by the first
admissible lag, the short radial estimate controls the smaller height.
No bound forcing the strict U₃ test to be continuous is claimed. -/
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

def jump (c ℓ : ℝ) := ((c*ℓ)^2)⁻¹

theorem low_height (n : 0 < N) (q : 0 < Q) (h : 0 < c) (l : 0 < ℓ)
    (x : c*Q*ℓ ≤ r) :
    (N*r^2*Q)⁻¹ ≤ jump c ℓ / effective N Q := by
  have a := pow_le_pow_left₀ (by positivity : 0 ≤ c*Q*ℓ) x 2
  refine (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a n.le) q.le)).trans_eq ?_
  unfold jump effective
  field_simp

theorem short_jump (F : Profile P i j) (st : P.t₁ ≤ F.lag) :
    F.ss ≤ jump F.c F.lag / effective P.N F.Q := by
  have p := F.hQ
  have n := P.hN
  have c := F.hc
  have l := F.law.lp
  by_cases h : 0 < F.ss
  · obtain ⟨t,a,u,b,d,e⟩ := F.second_peak h
    have g : |t-u| ≤ F.lag := by rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
    rw [← e]
    rcases le_total (P.r i j u) (P.r i j t) with h|h
    · refine min_le_of_left_le (low_height n p c l ?_)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left d p.le).trans
        (le_add_of_nonneg_left (F.hsep _ b).le)) c.le).trans (F.law.low u b t a g h)
    · rw [abs_sub_comm] at g d
      refine min_le_of_right_le (low_height n p c l ?_)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left d p.le).trans
        (le_add_of_nonneg_left (F.hsep _ a).le)) c.le).trans (F.law.low t a u b g h)
  exact (le_of_not_gt h).trans (by unfold jump effective; positivity)

theorem early (ap : cal.Applies e) (endtime : P.t₁ ≤ cell B.T B.L0) :
    let J := jump cal.c (cell B.T B.L0)
    let E := effective P.N e.initialScale
    secondary e (cell B.T B.L0) * E ≤ J ∧
    primary e * secondary e (cell B.T B.L0) ≤ cal.theta^2 * J := by
  obtain ⟨F,q,c,_,_,_,l,t,_⟩ := ap
  have a : 0 < effective P.N F.Q := by unfold effective; positivity [P.hN,F.hQ]
  have x := (le_div_iff₀ a).mp (short_jump F (endtime.trans_eq l.symm))
  have y := mul_le_mul_of_nonneg_right (F.deflection t) F.hss
  rw [mul_right_comm (cal.theta^2),mul_assoc] at y
  have u := y.trans (mul_le_mul_of_nonneg_left x (sq_nonneg _))
  rw [F.peak_eq] at u
  unfold Profile.ss at x u
  rw [q,l,c] at x u
  exact ⟨x,u⟩

end Passages.Marks
end
end CoulombR12
