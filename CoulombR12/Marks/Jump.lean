import CoulombR12.Marks.Early

/-! Uniform jump estimates for all entries of the angular list. -/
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
open Individual
variable {Λ : Finset ℝ} {ν ε x : ℝ}

structure Jump (cal : Calibration B) (Λ : Finset ℝ) (ψ N : ℝ) : Prop where
  one : 1 ≤ N
  pos : 0 < ψ
  tail : jump cal.c (cell B.T B.L0) ≤ N^(ψ/1000)
  pair : cal.theta^2 * jump cal.c (cell B.T B.L0) ≤ N^(ψ/1000)
  angle : ∀ ν ∈ Λ, cal.theta^2 * jump cal.c (cell B.T B.L0) ≤ N^(ν/2)

theorem jump_list (cal : Calibration B) (pp : 0 < ψ) (an : ∀ ν ∈ Λ, 0 < ν) :
    ∀ᶠ N : ℝ in atTop, Jump cal Λ ψ N := by
  let J := jump cal.c (cell B.T B.L0)
  have j : 0 ≤ J := by unfold J jump; positivity
  have small (x a : ℝ) (h : 0 ≤ x) (p : 0 < a) : ∀ᶠ N : ℝ in atTop, x ≤ N^a := by
    simpa using Repeat.power p h
  have p : 0 < ψ/1000 := by positivity
  have g := mul_nonneg (sq_nonneg cal.theta) j
  have r : ∀ᶠ N : ℝ in atTop, ∀ ν ∈ Λ, cal.theta^2*J ≤ N^(ν/2) :=
    (eventually_all_finset Λ).mpr (fun ν hv => small _ _ g (half_pos (an ν hv)))
  filter_upwards [eventually_ge_atTop (1:ℝ),small _ _ j p,small _ _ g p,r] with N x y z k
  exact ⟨x,pp,y,z,k⟩

namespace Jump
variable (m : Jump cal Λ ψ P.N)
include m

theorem secondary_cap (ap : cal.Applies e) (off : ¬ marked B ψ e)
    (t : P.t₁ ≤ cell B.T B.L0) :
    secondary e (cell B.T B.L0) ≤ P.N^(-ψ/40) := by
  have low := eligible off
  have h := Angles.cube P.hN (show P.N^(-(1/3:ℝ)+10*ψ) ≤ e.initialScale from low.le)
  have b : 0 < effective P.N e.initialScale := (Real.rpow_pos_of_pos P.hN _).trans_le h
  apply le_of_mul_le_mul_right _ b
  refine (early ap t).1.trans (m.tail.trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos P.hN _).le)
  rw [← Real.rpow_add P.hN]
  exact Real.rpow_le_rpow_of_exponent_le m.one (by linarith [m.pos])

theorem cap (ap : cal.Applies e) (hv : ν ∈ Λ)
    (t : P.t₁ ≤ cell B.T B.L0) : Angles.cap e (cell B.T B.L0) ν := by
  intro p
  apply le_of_mul_le_mul_left _ ((Real.rpow_pos_of_pos P.hN _).trans p)
  refine (early ap t).2.trans ((m.angle ν hv).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.le (Real.rpow_pos_of_pos P.hN _).le)
  rw [← Real.rpow_add P.hN,show 2*ν + -3*ν/2 = ν/2 by ring]

end Jump
end Passages.Marks
end
end CoulombR12
