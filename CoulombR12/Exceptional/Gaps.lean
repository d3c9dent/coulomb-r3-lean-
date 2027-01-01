import CoulombR12.Exceptional.Targets

/-! The contribution of the omitted times. Only the measure of the
complement and the number of closed intervals enter. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
variable {q₀ : Site} {J : Set ℝ}
variable {Y : Piece} {n m : ℕ} {Z₀ : Curve}

variable {F : ListOf m}

theorem omitted_duration (h : Trace T D Z) (hl : l.1 ∈ Icc 0 T)
    (hp : p ≤ d/2) (hv : ‖v‖ ≤ R)
    (g : v ∈ contacts P K l Z d p (omitted F)) :
    p ≤ ((times T).restrict (enlarge F p)).real
      ((fun s => (s,v)) ⁻¹' close P K l Z (d/2) (width P R D*p)) := by
  obtain ⟨t,ht,f,k,lag,hit⟩ := g
  obtain ⟨a,u,ha,hu,j,y⟩ := inward_interval hl ht lag hp
  have w : Icc a u ⊆ Icc 0 T := Icc_subset_Icc ha hu
  have x : Icc a u ⊆ enlarge F p := fun _ hs => enlarged_times F f (y _ hs).2
  have z : Icc a u ⊆ (fun s => (s,v)) ⁻¹' close P K l Z (d/2) (width P R D*p) :=
    fun s hs => ⟨k,(y s hs).1,persists h hl ht (w hs) hv (y s hs).2 hit⟩
  refine le_trans ?_ (measureReal_mono z)
  rw [measureReal_restrict_apply measurableSet_Icc,inter_eq_left.mpr x,times,
    measureReal_restrict_apply measurableSet_Icc,inter_eq_left.mpr w,Real.volume_real_Icc]
  exact j.trans (le_max_left ..)

theorem omitted_spread (h : Trace T D Z₀) (k : MeasurableSet K) (hl : l.1 ∈ Icc 0 T)
    (pp : 0 < p) (pu : p ≤ 1) (hp : p ≤ d/2) (mn : m ≤ n)
    (y : Covers P D p Z₀ F)
    (low : localDensity P K R (d/2) (radius P R D p) l ≤ p^(1.98:ℝ)) :
    (velocities R).real (contacts P K l Z₀ d p (omitted F)) ≤
      (D+2*n+2)*p^(0.215:ℝ) := by
  let ν := (times T).restrict (enlarge F p)
  let L := (D+2*n+1)*p^(0.45:ℝ)
  have dn := h.nn
  have lp : 0 < L := by unfold L; positivity
  have l₁ : ν.real univ ≤ L := by
    rw [show ν = (times T).restrict (enlarge F p) from rfl,
      measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    exact (enlarged_volume pp pu mn y.time).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (by positivity))
  let E := close P K l Z₀ (d/2) (width P R D*p)
  let G := Prod.mk l ⁻¹' testing P K (d/2) (2*(width P R D*p))
  let V := contacts P K l Z₀ d p (omitted F)
  have gm : MeasurableSet G := (testing_meas P k _ _).preimage (measurable_const.prodMk measurable_id)
  have sub : ∀ v ∈ V ∩ ball (0:R3) R, p ≤ ν.real ((fun s => (s,v)) ⁻¹' E) :=
    fun v hv => omitted_duration h hl hp (mem_ball_zero_iff.mp hv.2).le hv.1
  have eq : (velocities R).real (V ∩ ball (0:R3) R) = (velocities R).real V := by
    rw [measureReal_def,measureReal_def,velocities,Measure.restrict_apply' measurableSet_ball,
      Measure.restrict_apply' measurableSet_ball,inter_assoc,inter_self]
  have i := square_cost (ν':=velocities R) (close_meas P k l h.cont _ _) gm
    (fun _ _ _ => close_pair P) pp sub l₁ lp
  rw [eq] at i
  have b : (ν.prod (pairs R)).real G ≤ p^(1.98:ℝ) := by
    rw [show ν = (times T).restrict (enlarge F p) from rfl,Measure.restrict_prod_eq_prod_univ,
      measureReal_restrict_apply gm]
    exact (measureReal_mono inter_subset_left).trans low
  have g := square_power (M:=D+2*n+1) (α:=0.45) (β:=1.98) pp (by positivity)
    (i.trans (mul_le_mul_of_nonneg_left b lp.le))
  rw [show D+2*n+1+1=D+2*n+2 by ring,
    show ((0.45:ℝ)+1.98-2)/2=0.215 by norm_num] at g
  exact g

end Exceptional
end
end CoulombR12
