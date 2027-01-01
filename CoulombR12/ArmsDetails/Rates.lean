import CoulombR12.ArmsDetails.Cycle

/-! All three rules with their constants and the surviving slower speed on a closed arm. Cancel this factor against the direct arm before replacing Q by its upper bound. -/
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
variable {f : Tests} (obs : Pair B L J C p q p' q' σ Z f)
    (rg : Ranges p q p' q') (rad : Radius b R p q p' q' r σ δ γ)

include vol localJ mj sub cp bp mx mz obs rg rad in
theorem path_rule (ru : R ≤ 1) (d : ∀ t ∈ J, ‖(X t).1-(Z t).1‖ ≤ K) (l : List Edge) :
    ∃ lam : ℝ, R ≤ lam ∧ (l ≠ [] → lam = 1) ∧
      chain B L J C (last J f) l X ≤
        (match l with
        | [] => price C γ
        | _::tail => step C J ^ tail.length * price C γ * ENNReal.ofReal (factor C*(1+K)^2)) *
        peak J b lam X Z := by
  cases l with
  | nil => exact ⟨δ,rad.lo,by simp,by rw [chain];exact pair vol localJ mj sub cp bp mx obs rg rad⟩
  | cons e t =>
    refine ⟨1,ru,fun _ => rfl,?_⟩
    exact (long_one vol localJ mj sub cp bp mx mz obs rg rad e t d).trans_eq (mul_assoc _ _ _).symm

include vol localJ mj sub cp bp mx rg in
theorem cycle (cut : Cutoffs b β R) (pay : β ≤ p*q ∨ β ≤ p'*q')
    (z : Pair B L J C p q p' q' 1 X f) (e : Edge) (l : List Edge) :
    chain B L J C (last J f) (e::l) X ≤
      step C J ^ (l.length+1) * price C 1 * ENNReal.ofReal (1/b) := by
  simpa only [ENNReal.ofReal_one,mul_one] using
    closed vol localJ mj sub cp bp mx z rg (base_scale cut rg pay) rfl e l

include vol localJ mj sub cp bp mx rg in
theorem speed_gain (cut : Cutoffs b β R) (pay : β ≤ p'*q') (sl : q' ≤ q)
    (z : Pair B L J C p q p' q' q' X f) (e : Edge) (l : List Edge) :
    chain B L J C (last J f) (e::l) X ≤
      step C J ^ (l.length+1) * price C 1 * ENNReal.ofReal (min q q') * ENNReal.ofReal (1/b) := by
  rw [min_eq_right sl]
  exact closed vol localJ mj sub cp bp mx z rg (speed_scale cut rg pay sl) rfl e l

variable {I D H : ℝ≥0∞}

theorem cancel (bp : 0 < b) (speed : 0 < γ) (pQ : 0 < Q) (qu : Q ≤ 2)
    (k : 0 ≤ K) (x : I ≤ H * ENNReal.ofReal γ * ENNReal.ofReal (1/(b*Q)))
    (y : D ≤ ENNReal.ofReal (K/(b*γ))) :
    I*D ≤ H * ENNReal.ofReal (K/(b^2*Q)) ∧
    I*D ≤ H * ENNReal.ofReal (2*K/(b*Q)^2) := by
  have h : I*D ≤ H * ENNReal.ofReal (K/(b^2*Q)) := by
    refine (mul_le_mul' x y).trans_eq ?_
    rw [mul_assoc,mul_assoc,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  refine ⟨h,h.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))⟩
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right qu k]

end
end CoulombR12.ArmsDetails
