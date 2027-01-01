import CoulombR12.ArmsDetails.Mixed

/-! Integrate the remaining chain over one free phase for each internal vertex. The first step after the two-test section is mixed, each subsequent step is a leaf. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ArmsDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open ShortTwo (Short Preserves)
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q u v : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {p' q' t' : ℝ} {L₀ : ℝ≥0∞}
    {m σ τ ξ δ β γ μ : ℝ} {E : Set PhasePoint} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)

variable (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (cp : 0 < C) (bp : 0 < b) (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 1)
    (mx : Measurable X) (my : Measurable Y) (mz : Measurable Z)

structure Edge where
  p : ℝ
  q : ℝ
  hp : 0 < p
  hq : 0 < q
  top : q ≤ 1

abbrev Line := ℝ → PhasePoint

/-- The innermost two tests are kept together. The remaining successive free vertices have distinct phase variables. -/
def chain (B : ExtendedBackground) (L : RoughSpatialField) (J : Set ℝ)
    (C : ℝ) (last : Line → ℝ≥0∞) : List Edge → Line → ℝ≥0∞
  | [], X => last X
  | e::l, X => ∫⁻ z, W J C e.p e.q X (path B L z) * chain B L J C last l (path B L z)

def step (C : ℝ) (J : Set ℝ) := ENNReal.ofReal (factor C)*volume J

lemma moving (B : ExtendedBackground) (L : RoughSpatialField) (z : PhasePoint) :
    Measurable (path B L z) :=
  (move_m B L).comp (measurable_id.prodMk measurable_const)

variable {last : Line → ℝ≥0∞} {H : ℝ≥0∞}
    (endpair : ∀ Y : Line, Measurable Y → last Y ≤ H * peak J b δ Y Z)

include vol localJ mj sub cp bp mx mz endpair in
theorem extend (dp : 0 < δ) (e : Edge) (l : List Edge) :
    chain B L J C last (e::l) X ≤
      step C J ^ l.length * H * (ENNReal.ofReal (factor C / b) * volume J) := by
  induction l generalizing X e with
  | nil =>
    rw [chain,List.length_nil,pow_zero,one_mul]
    simp only [chain]
    refine le_trans ?_ (mul_le_mul' (le_refl H)
      (mixed vol localJ mj sub cp bp e.hp e.hq e.top mx mz dp))
    have m : Measurable fun z => W J C e.p e.q X (path B L z) * peak J b δ (path B L z) Z :=
      (box_meas _ _ _ _ _ _ mx).mul (peak_meas _ _ _ _ _ mz)
    rw [←lintegral_const_mul _ m]
    refine lintegral_mono fun z => ?_
    rw [mul_left_comm H]
    exact mul_le_mul' le_rfl (endpair _ (moving B L z))
  | cons f l ih =>
    rw [chain,List.length_cons,pow_succ']
    refine le_trans (lintegral_mono fun z =>
      mul_le_mul' le_rfl (ih (moving B L z) f)) ?_
    rw [lintegral_mul_const _ (box_meas _ _ _ _ _ _ mx)]
    refine (mul_le_mul' (leaf vol mj sub cp e.hp e.hq e.top mx) le_rfl).trans_eq ?_
    unfold step
    simp only [mul_assoc]

end
end CoulombR12.ArmsDetails
