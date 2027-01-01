import CoulombR12.Fan.Middle

/-! The short-lag bound keeps the actual time spent close by the outer paths. Singleton prefixes are covered by the one-time ball bound. -/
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

def together (s p : ℝ) (X Z : ℝ → PhasePoint) :=
  {a ∈ Icc 0 s | dist (Z a).1 (X a).1 ≤ p}

theorem tog_meas (hx : Measurable X) (hz : Measurable Z) :
    MeasurableSet (together s p X Z) :=
  measurableSet_Icc.inter (measurableSet_le (hz.fst.dist hx.fst) measurable_const)

lemma tog_fin (s p : ℝ) (X Z : ℝ → PhasePoint) : volume (together s p X Z) ≠ ⊤ :=
  ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono (sep_subset ..))

def nearCoeff (B : IntervalBackground) (R : ℝ) := cubic B*(swept R)^3
lemma near_nn (B : IntervalBackground) (rn : 0 ≤ R) : 0 ≤ nearCoeff B R := by
  unfold nearCoeff swept
  positivity [cubic_nn B]

theorem close (hs : s ∈ Icc 0 B.T) (hR : B.C0+B.Emax ≤ R) (hb : 0 < b)
    (hx : Track s b R X) (hz : Track s b R Z) (pp : 0 < p) (pd : p ≤ δ)
    (v : volume.real (together s (3*swept R*δ) X Z) ≤ M)
    (i : ∀ y ∈ U, supported B y ∧ ∃ t ∈ Icc 0 s, ∃ u ∈ Icc 0 s,
      |u-t| ≤ δ ∧ aim X B p y t ∧ aim Z B p y u) :
    (Initial.law B).real U ≤ nearCoeff B R * p^2 * (M+p) := by
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  have rp : 0 < swept R*p := by unfold swept; positivity
  have mm := measureReal_nonneg.trans v
  have cn := near_nn B rn
  have sp : 0 < swept R := by unfold swept; positivity
  let J := together s (3*swept R*δ) X Z
  by_cases ps : p ≤ s
  · let E := {w : PhasePoint × ℝ | w.2 ∈ J ∧ supported B w.1 ∧ aim X B (swept R*p) w.1 w.2}
    have m : MeasurableSet E := (measurable_snd (tog_meas hx.meas hz.meas)).inter
      ((measurableSet_le (measurable_fst.fst.norm.add measurable_fst.snd.norm) measurable_const).inter
        (aim_meas B hx.meas measurable_snd measurable_fst _))
    have bound : ∀ a ∈ J, (Initial.law B).real ((fun y => (y,a)) ⁻¹' E) ≤ cubic B*(swept R*p)^3 :=
      fun a ha => ball_cost (Icc_subset_Icc le_rfl hs.2 ha.1) rp.le (X a).1 (fun _ l => l.2)
    have step : ∀ y ∈ U, p ≤ volume.real (Prod.mk y ⁻¹' E) := by
      intro y e
      obtain ⟨z,t,ht,u,hu,l,x,w⟩ := i y e
      have hy := movable hs hb hR z
      obtain ⟨I,_,g,r⟩ := interval ht pp ps
      have f : volume (Prod.mk y ⁻¹' E) ≠ ⊤ := ne_top_of_le_ne_top
        (tog_fin s _ X Z) (measure_mono (fun _ h => h.1))
      refine g.trans (measureReal_mono ?_ f)
      intro a ha
      obtain ⟨j,h⟩ := r a ha
      have o := persist hx hy rn ht j h x
      refine ⟨⟨j,?_⟩,z,o⟩
      have l₁ : |a-u| ≤ 2*δ := by
        rw [← Real.dist_eq] at l h ⊢
        linarith [dist_triangle a t u,dist_comm t u]
      have g₁ := (hz.lip hu j).trans (mul_le_mul_of_nonneg_left l₁ rn)
      have g₂ := (hy.lip hu j).trans (mul_le_mul_of_nonneg_left l₁ rn)
      have w' : dist (Z u).1 (free B y u).1 ≤ p := (dist_comm ..).le.trans w
      have t₁ := dist_triangle4 (Z a).1 (Z u).1 (free B y u).1 (free B y a).1
      have t₂ := dist_triangle (Z a).1 (free B y a).1 (X a).1
      rw [dist_comm (free B y u).1] at t₁
      have l₂ := mul_le_mul_of_nonneg_left pd rn
      change dist (Z a).1 (X a).1 ≤ _
      unfold swept at o ⊢
      linarith
    have a := pay m (tog_meas hx.meas hz.meas) (tog_fin s _ X Z) (fun _ h => h.1) bound pp step
    apply le_of_mul_le_mul_left _ pp
    refine a.trans ((mul_le_mul_of_nonneg_right (v.trans (le_add_of_nonneg_right pp.le))
      (by positivity [cubic_nn B])).trans_eq ?_)
    unfold nearCoeff
    ring
  · have e : (Initial.law B).real U ≤ cubic B*(swept R*p)^3 := by
      refine ball_cost (left_mem_Icc.mpr B.hT.le) rp.le (X 0).1 ?_
      intro y hy
      obtain ⟨z,t,ht,_,_,_,x,_⟩ := i y hy
      refine ⟨z,persist hx (movable hs hb hR z) rn ht (left_mem_Icc.mpr hs.1) ?_ x⟩
      rw [zero_sub,abs_neg,abs_of_nonneg ht.1]
      exact ht.2.trans (le_of_not_ge ps)
    refine e.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left mm) (by positivity : 0 ≤ nearCoeff B R * p^2)))
    unfold nearCoeff
    exact le_of_eq (by ring)

end
end CoulombR12.Fan
