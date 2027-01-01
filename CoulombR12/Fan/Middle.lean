import CoulombR12.Fan.Band

/-! Cost of two hits against fixed outer paths within the local expansion window. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

def aim (X : ℝ → PhasePoint) (B : IntervalBackground) (r : ℝ) (y : PhasePoint) (t : ℝ) :=
  dist (free B y t).1 (X t).1 ≤ r

lemma aim_meas {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} {g : Ω → PhasePoint}
    (B : IntervalBackground) (hx : Measurable X) (hf : Measurable f) (hg : Measurable g) (r : ℝ) :
    MeasurableSet {w | aim X B r (g w) (f w)} :=
  measurableSet_le ((B.hΦ_joint.comp (hf.prodMk hg)).fst.dist (hx.comp hf).fst) measurable_const

def midCoeff (B : IntervalBackground) (R : ℝ) := 32*sixth B*(swept R)^6
lemma mid_nn (B : IntervalBackground) (R : ℝ) : 0 ≤ midCoeff B R := by
  unfold midCoeff
  positivity [sixth_nn B]

theorem middle (hs : s ∈ Icc 0 B.T) (hR : B.C0+B.Emax ≤ R) (hb : 0 < b)
    (hx : Track s b R X) (hz : Track s b R Z) (pp : 0 < p)
    (small : p ≤ d/4) (lp : 0 ≤ ℓ) (sh : 2*ℓ ≤ Local.localTime B.L0)
    (i : ∀ y ∈ U, supported B y ∧ ∃ t ∈ Icc 0 s, ∃ u ∈ Icc 0 s,
      d ≤ |u-t| ∧ |u-t| ≤ ℓ ∧ aim X B p y t ∧ aim Z B p y u) :
    (Initial.law B).real U ≤ midCoeff B R * p^4 * (d^3)⁻¹ * ℓ := by
  have dp : 0 < d := by linarith
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  have rp : 0 < swept R*p := by unfold swept; positivity
  let E := {w : PhasePoint × ℝ × ℝ | w.2 ∈ band s d ℓ ∧ aim X B (swept R*p) w.1 w.2.1 ∧
    aim Z B (swept R*p) w.1 w.2.2}
  have m : MeasurableSet E := (measurable_snd (band_meas ..)).inter
    ((aim_meas B hx.meas measurable_snd.fst measurable_fst _).inter
      (aim_meas B hz.meas measurable_snd.snd measurable_fst _))
  let c := sixth B * ((d/2)^3)⁻¹ * (swept R*p)^6
  have bound : ∀ v ∈ band s d ℓ, (Initial.law B).real ((fun y => (y,v)) ⁻¹' E) ≤ c := by
    rintro ⟨t,u⟩ ⟨ht,hu,l,j⟩
    have r := Icc_subset_Icc (le_refl (0:ℝ)) hs.2
    exact two_cost (r ht) (r hu) (half_pos dp) l (j.trans sh) rp.le (X t).1 (Z u).1
      (fun _ g => g.2)
  have step : ∀ y ∈ U, p^2 ≤ (volume.prod volume).real (Prod.mk y ⁻¹' E) := by
    intro y e
    obtain ⟨a,t,ht,u,hu,l,v,ax,az⟩ := i y e
    have hy := movable hs hb hR a
    obtain ⟨I,g,k⟩ := rectangle ht hu l v small pp
    have f : (volume.prod volume) (Prod.mk y ⁻¹' E) ≠ ⊤ := ne_top_of_le_ne_top
      (band_finite s d ℓ) (measure_mono (fun _ w => w.1))
    refine g.trans (measureReal_mono ?_ f)
    intro w hw
    obtain ⟨j,w₁,w₂⟩ := k w hw
    exact ⟨j,persist hx hy rn ht j.1 w₁ ax,persist hz hy rn hu j.2.1 w₂ az⟩
  have a := pay m (band_meas ..) (band_finite s d ℓ) (fun _ g => g.1) bound (pow_pos pp 2) step
  apply le_of_mul_le_mul_left _ (pow_pos pp 2)
  refine a.trans ((mul_le_mul_of_nonneg_right (band_volume (hs.2.trans B.hT_le_one) d lp)
    (show 0 ≤ c by unfold c; positivity [sixth_nn B])).trans_eq ?_)
  unfold midCoeff c
  field_simp
  ring

end
end CoulombR12.Fan
