import CoulombR12.Returns.Flights

/-! Estimates for both time orders of the characteristic flow. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Density
variable {T s t u R : ℝ} (P : Density T) {z : PhasePoint}

theorem m_nonneg : 0 ≤ P.M := le_max_left ..

theorem curve_cont (s : ℝ) (z : PhasePoint) : Continuous fun t => P.move s t z :=
  P.move_cont continuous_const continuous_id continuous_const

theorem rhs_cont (s : ℝ) (z : PhasePoint) :
    ContinuousOn (fun r => ((P.move s r z).2,selfField P.f r (P.move s r z).1)) (Icc 0 T) := by
  have m : MapsTo (fun r => (r,(P.move s r z).1)) (Icc 0 T) (Icc 0 T ×ˢ (univ : Set R3)) :=
    fun _ ht => ⟨ht,trivial⟩
  have e := P.ce.comp (continuousOn_id.prodMk (P.curve_cont s z).fst.continuousOn) m
  exact (P.curve_cont s z).snd.continuousOn.prodMk e

theorem pos_step (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (z : PhasePoint) :
    (P.move s u z).1 - (P.move s t z).1 = ∫ r in t..u, (P.move s r z).2 := by
  let w := P.move s t z
  have i := (((P.rhs_cont t w).integrableOn_Icc (μ:=volume)).mono_set
    (uIcc_subset_Icc ht hu)).intervalIntegrable
  have e := congrArg (ContinuousLinearMap.fst ℝ R3 R3) (P.move_ode ht hu w)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ i,add_comm] at e
  rw [← P.move_comp hs ht hu]
  refine (sub_eq_iff_eq_add.mpr e).trans (intervalIntegral.integral_congr ?_)
  exact fun r hr => congrArg Prod.snd (P.move_comp hs ht (uIcc_subset_Icc ht hu hr) z)

theorem vel_step (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (z : PhasePoint) :
    (P.move s u z).2 - (P.move s t z).2 =
      ∫ r in t..u, selfField P.f r (P.move s r z).1 := by
  let w := P.move s t z
  have i := (((P.rhs_cont t w).integrableOn_Icc (μ:=volume)).mono_set
    (uIcc_subset_Icc ht hu)).intervalIntegrable
  have e := congrArg (ContinuousLinearMap.snd ℝ R3 R3) (P.move_ode ht hu w)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ i,add_comm] at e
  rw [← P.move_comp hs ht hu]
  refine (sub_eq_iff_eq_add.mpr e).trans (intervalIntegral.integral_congr ?_)
  exact fun r hr => congrArg (fun p : PhasePoint => selfField P.f r p.1)
    (P.move_comp hs ht (uIcc_subset_Icc ht hu hr) z)

theorem vel_dist (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    dist (P.move s t z).2 z.2 ≤ P.M * |t-s| := by
  have v := P.vel_step hs hs ht z
  rw [P.move_self hs] at v
  rw [dist_eq_norm,v]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    fun r hr => P.be _ (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)) _

theorem speed (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hz : ‖z.2‖ ≤ R) :
    ‖(P.move s t z).2‖ ≤ R + P.M * T := by
  have e : |t-s| ≤ T := abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [ht.2,hs.1]⟩
  have b := (P.vel_dist hs ht z).trans (mul_le_mul_of_nonneg_left e P.m_nonneg)
  rw [dist_eq_norm] at b
  linarith [norm_sub_norm_le (P.move s t z).2 z.2]

theorem pos_dist (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (hz : ‖z.2‖ ≤ R) : dist (P.move s u z).1 (P.move s t z).1 ≤ (R+P.M*T)*|u-t| := by
  rw [dist_eq_norm,P.pos_step hs ht hu]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    fun r hr => P.speed hs (uIcc_subset_Icc ht hu (uIoc_subset_uIcc hr)) hz

end Density

namespace Returns
variable {T R s t u p : ℝ} {x v w : R3} (P : Density T)

theorem persist (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hit : dist (pos P ((s,x),t) v) (pos P ((s,x),t) w) ≤ p)
    (h : 2*(R+P.M*T)*|u-t| ≤ p) :
    dist (pos P ((s,x),u) v) (pos P ((s,x),u) w) ≤ 2*p := by
  have a := P.pos_dist (z:=(x,v)) hs ht hu hv
  have b := P.pos_dist (z:=(x,w)) hs ht hu hw
  have c := dist_triangle (pos P ((s,x),u) v) (pos P ((s,x),t) v) (pos P ((s,x),u) w)
  have d := dist_triangle_right (pos P ((s,x),t) v) (pos P ((s,x),u) w) (pos P ((s,x),t) w)
  simp only [pos] at c d hit ⊢
  linarith

end Returns
end
end CoulombR12
