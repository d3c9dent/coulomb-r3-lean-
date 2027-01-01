import CoulombR12.QuietDetails.Cubic

/-! The nonisolated impulse admits one prefactor independent of A₀ and both time prefixes. No concentration outside the recent interval is needed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.QuietDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {k : ℕ} {P : GroupSystem k} {N D Tbar s A H : ℝ}
    {B : VlasovBackground} {p : LocalTestParams}
set_option synthInstance.maxSize 8192

theorem recent (ha : 0 < A) (hh : 0 ≤ H) (e : LocalEdge P)
    (h0 : P.t₀ = 0) (bt : 0 < Tbar) (hs : s ≤ P.t₁) (ht : P.t₁ ≤ B.T)
    (hn : 3 ≤ P.N) (tr : Inputs.Amount e B A H)
    (hw : (e.omega B.T Tbar A).real univ ≤ P.N^(4*p.sigma)) :
    impulse P.N s (Repeat.radius e) ≤
      H*(Real.sqrt (A*Real.log P.N)*P.N^(-(1/2:ℝ)+2*p.sigma)) := by
  rw [LocalEdge.omega,P.pulseWeightMeasure_real_univ e.left e.right h0 e.property.2
    (regular e h0 le_rfl).pos B.hT bt ha hn ht] at hw
  exact (impulse_le e h0 hs).trans (tr.trans
    (mul_le_mul_of_nonneg_left (MixedDetails.recent p (by linarith) ha.le hw) hh))

theorem uniform (p : LocalTestParams) (H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 0 < A → ∀ᶠ N : ℝ in atTop,
    ∀ (k : ℕ) (P : GroupSystem k), P.N = N → ∀ (e : LocalEdge P)
    (B : VlasovBackground) (Tbar : ℝ), 0 < Tbar → P.t₀ = 0 → P.t₁ ≤ B.T →
    Inputs.Amount e B A H →
    ((e.dStar Tbar).real univ ≤ N^(-p.a/2) ∨
      (e.omega B.T Tbar A).real univ ≤ N^(4*p.sigma)) →
    ∀ s ≤ P.t₁, impulse N s (Repeat.radius e) ≤ C*N^(-(1/3:ℝ)-p.a/6) := by
  refine ⟨max 2 H,by positivity,?_⟩
  intro A ha
  filter_upwards [eventually_ge_atTop (3:ℝ),MixedDetails.recent_power p ha]
    with N hn bound k P eq e B Tbar bt h0 ht tr h s hs
  subst N
  have np := P.hN
  rcases h with d|w
  · have du := d.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ P.N)
      (show -p.a/2 ≤ 0 by linarith [p.a_pos]))
    exact (cubic e h0 bt hs (ht.trans B.hT_le_one) du).trans
      (mul_le_mul (le_max_left _ _) (MixedDetails.weak p np (positive e h0 bt).le d)
        (by positivity) (by positivity))
  · rw [LocalEdge.omega,P.pulseWeightMeasure_real_univ e.left e.right h0 e.property.2
      (regular e h0 le_rfl).pos B.hT bt ha hn ht] at w
    exact (impulse_le e h0 hs).trans (tr.trans
      (mul_le_mul (le_max_right _ _) (bound _ w) (by positivity) (by positivity)))

end
end CoulombR12.QuietDetails
