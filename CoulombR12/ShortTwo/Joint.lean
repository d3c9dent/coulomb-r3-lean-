import CoulombR12.ShortTwo.Path

/-! Joint phase and two-time restrictions without requiring the feasible set to factor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortTwo
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q W : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {f : ℝ → ℝ → PhasePoint → ℝ≥0∞}
    {p' q' t' : ℝ} {L₀ : ℝ≥0∞} {m σ τ ξ δ β γ : ℝ} {E : Set PhasePoint}
    {x₀ v₀ : R3} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)
open TwoChords.Residence (base thick thin Moves)
variable {μ : ℝ}

include vol localJ in
theorem joint (rg : Ranges p q p' q')
    (rad : Radius b R p q p' q' r σ δ γ)
    (cp : 0 < C) (hb : 0 < b) (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (mf : ∀ t t', Measurable (f t t'))
    (top : ∀ t ∈ J, ∀ t' ∈ J, ∀ z, f t t' z ≤ ENNReal.ofReal (weightPair p q p' q'))
    (seen : ∀ t ∈ J, ∀ t' ∈ J, ∀ z, f t t' z ≠ 0 →
      Pinned C p q p' q' σ X (path B L z) Z t t') :
    (∫⁻ t in J, ∫⁻ t' in J, ∫⁻ z, f t t' z) ≤
      ENNReal.ofReal (kernelFactor (2*C) * γ) * peak J b δ X Z := by
  refine ShortTwo.collapse vol localJ (by positivity : 0 < 2*C) rg.rad rg.rad' rad.time
    rg.sp rg.sp' rad.speed hb rad.wide rad.price rad.gain.le mj sub mf ?_
  intro t ht t' ht'
  exact bound_of_pinned rg rad cp (top t ht t' ht') (seen t ht t' ht')

def Travels (C q : ℝ) (Y Z : ℝ → PhasePoint) (t t' : ℝ) :=
  ∀ u ∈ uIcc t' t, ‖(Y u).2-(Z u).2‖ ≤ C*q

lemma drift_of (x : Moves B Y) (y : Moves B Z) (ht : t ∈ Kick.span B)
    (ht' : t' ∈ Kick.span B) (v : Travels C q Y Z t t') :
    TwoChords.drift C q Y Z t t' := by
  refine ⟨?_,v _ right_mem_uIcc⟩
  rw [sub_sub_sub_comm,x.delta ht ht',y.delta ht ht',
    ←intervalIntegral.integral_sub (x.int ht' ht) (y.int ht' ht)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun u h => v u (uIoc_subset_uIcc h))

lemma cutoffs (pn : 1 ≤ N) (mp : 0 ≤ μ) :
    Cutoffs (thin μ N) (base μ N) (thick μ N) := by
  have np := zero_lt_one.trans_le pn
  unfold thin base thick
  refine ⟨by positivity,by positivity,Real.rpow_le_rpow_of_exponent_le pn (by linarith),?_⟩
  rw [←Real.rpow_add np,←Real.rpow_mul_natCast np.le]
  exact le_of_eq (by congr 1;push_cast;ring)

def free (A : FlowData a T) (z : PhasePoint) (t : ℝ) :=
  moveOnInterval A.extended A.field t z

def Moving (a T : ℝ) (Z : ℝ → PhasePoint) :=
  ContinuousOn Z (Icc (-a) T) ∧
    ∀ t ∈ Icc (-a) T, (Z t).1-(Z 0).1 = ∫ r in (0:ℝ)..t, (Z r).2

lemma moving (A : FlowData a T) (z : PhasePoint) : Moving a T (free A z) := by
  have h := Residence.free (Monitor.clock A) A.field z
  exact ⟨h.cont,h.move⟩

end
end CoulombR12.ShortTwo
