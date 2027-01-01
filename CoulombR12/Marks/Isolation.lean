import CoulombR12.Marks.Before

/-! Isolation on all marked edges at the common first occurrence.
The mass estimate in Before.marked_bound precedes all uses of bulk. -/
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

theorem shrink (B : VlasovBackground) (β : ℝ) (dp : d < 1/6) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, constant B β * raw N d ≤ ε * N^(-(1/3:ℝ)) := by
  have cp := const_pos B β
  have r : ∀ᶠ N : ℝ in atTop, constant B β / ε ≤ N^(1/6-d) := by
    simpa using Repeat.power (sub_pos.mpr dp) (div_pos cp ep).le
  filter_upwards [r,eventually_gt_atTop (0:ℝ)] with N h n
  have g := mul_le_mul_of_nonneg_right (div_le_iff₀ ep |>.mp h)
    (Real.rpow_pos_of_pos n (-(1/2:ℝ)+d)).le
  refine g.trans_eq ?_
  rw [mul_comm _ ε,mul_assoc,← Real.rpow_add n,show 1/6-d+(-(1/2:ℝ)+d) = -(1/3:ℝ) by ring]

theorem all_isolated (B : VlasovBackground) (β : ℝ)
    (pp : 0 < ψ) (tiny : ψ < 1/1000) (hg : γ < ψ/2)
    (ca : 0 ≤ C) (ha : 0 < A) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {Ω : Type*} [MeasurableSpace Ω]
      {S : CharacteristicSample B n Ω} {w : Ω} {s : ℝ},
      Data B S w s P β γ A C Tbar → Before B P Tbar A ψ ε Λ →
        ∀ e : LocalEdge P, marked B ψ e → Isolated B e ε := by
  filter_upwards [margin (by linarith : 0 < 100*ψ) (by linarith : γ < 100*ψ) ca ha,
    tendsto_natCast_atTop_atTop.eventually (shrink B β (by linarith : 100*ψ < 1/6) ep)]
    with n m x P Ω inst S w s H h e tag
  rw [← H.physical.2.2.2.2.1] at x
  have b : Margin A C γ (100*ψ) P.N n := by rw [H.physical.2.2.2.2.1]; exact m
  exact (H.signal_bound b e (h.marked_bound tag).2).trans
    (x.trans (mul_le_mul_of_nonneg_left (H.trace b.nat e).1 ep.le))

end Passages.Marks
end
end CoulombR12
