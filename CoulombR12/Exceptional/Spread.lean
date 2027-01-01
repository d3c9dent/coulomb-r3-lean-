import CoulombR12.Exceptional.Square

/-! The persistence estimate for an arbitrary Lipschitz position target.
It uses no derivative of that target. -/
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

structure Trace (T D : ℝ) (Z : ℝ → R3) : Prop where
  nn : 0 ≤ D
  cont : Continuous Z
  lip : ∀ {t s : ℝ}, t ∈ Icc 0 T → s ∈ Icc 0 T → dist (Z t) (Z s) ≤ D * |t-s|

def close (P : Density T) (K : Set PhasePoint) (l : Launch)
    (Z : ℝ → R3) (d p : ℝ) := {z : ℝ × R3 |
  pre P l z.2 ∈ K ∧ d ≤ |z.1 - l.1| ∧ dist (pos P (l,z.1) z.2) (Z z.1) ≤ p}

theorem close_meas (P : Density T) (m : MeasurableSet K) (l : Launch)
    (h : Continuous Z) (d p : ℝ) : MeasurableSet (close P K l Z d p)  := by
  have k : MeasurableSet {z : ℝ × R3 | pre P l z.2 ∈ K} :=
    m.preimage (pre_cont P (continuous_const (y := l)) continuous_snd).measurable
  have a : MeasurableSet {z : ℝ × R3 | d ≤ |z.1 - l.1|} :=
    measurableSet_le measurable_const (by fun_prop)
  have b : MeasurableSet {z : ℝ × R3 | dist (pos P (l,z.1) z.2) (Z z.1) ≤ p} :=
    measurableSet_le ((pos_cont P (continuous_const.prodMk continuous_fst)
      continuous_snd).dist (h.comp continuous_fst)).measurable measurable_const
  exact k.inter (a.inter b)

theorem close_pair (P : Density T) {w : R3}
    (a : (t,v) ∈ close P K l Z d p) (b : (t,w) ∈ close P K l Z d p) :
    (l,t,v,w) ∈ testing P K d (2*p) := by
  refine ⟨⟨?_,a.1,b.1⟩,a.2.1,trivial⟩
  change dist (pos P (l,t) v) (pos P (l,t) w) ≤ 2*p
  exact (dist_triangle_right _ _ (Z t)).trans ((add_le_add a.2.2 b.2.2).trans_eq (two_mul _).symm)

def width (P : Density T) (R D : ℝ) := 1 + (R + P.M*T) + D

theorem persists (h : Trace T D Z) (hl : l.1 ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (hv : ‖v‖ ≤ R) (e : |s-t| ≤ p)
    (hit : dist (pos P (l,t) v) (Z t) ≤ p) :
    dist (pos P (l,s) v) (Z s) ≤ width P R D * p := by
  have i := P.pos_dist (z:=(l.2,v)) hl ht hs hv
  have e₁ := i.trans (mul_le_mul_of_nonneg_left e (add_nonneg ((norm_nonneg v).trans hv)
    (mul_nonneg P.m_nonneg (ht.1.trans ht.2))))
  have e₂ := (h.lip hs ht).trans (mul_le_mul_of_nonneg_left e h.nn)
  refine (dist_triangle _ (pos P (l,t) v) _).trans ?_
  refine (add_le_add e₁ ((dist_triangle_right _ _ (Z t)).trans (add_le_add hit e₂))).trans_eq ?_
  unfold width
  ring

def contacts (P : Density T) (K : Set PhasePoint) (l : Launch)
    (Z : ℝ → R3) (d p : ℝ) (I : Set ℝ) :=
  {v | ∃ t ∈ Icc 0 T, t ∈ I ∧ (t,v) ∈ close P K l Z d p}

theorem contact_duration (h : Trace T D Z) (hl : l.1 ∈ Icc 0 T)
    (hp : p ≤ d/2) (hv : ‖v‖ ≤ R) {b e : ℝ}
    (g : v ∈ contacts P K l Z d p (Icc b e)) :
    p ≤ ((times T).restrict (Icc (b-p) (e+p))).real
      ((fun s => (s,v)) ⁻¹' close P K l Z (d/2) (width P R D*p)) := by
  obtain ⟨t,ht,⟨tb,te⟩,k,lag,hit⟩ := g
  obtain ⟨a,u,ha,hu,j,y⟩ := inward_interval hl ht lag hp
  have w : Icc a u ⊆ Icc 0 T := Icc_subset_Icc ha hu
  have x : Icc a u ⊆ Icc (b-p) (e+p) := by
    intro s hs
    obtain ⟨i,r⟩ := abs_le.mp (y s hs).2
    exact ⟨by linarith,by linarith⟩
  have z : Icc a u ⊆ (fun s => (s,v)) ⁻¹' close P K l Z (d/2) (width P R D*p) :=
    fun s hs => ⟨k,(y s hs).1,persists h hl ht (w hs) hv (y s hs).2 hit⟩
  refine le_trans ?_ (measureReal_mono z)
  rw [measureReal_restrict_apply measurableSet_Icc,inter_eq_left.mpr x,times,
    measureReal_restrict_apply measurableSet_Icc,inter_eq_left.mpr w,Real.volume_real_Icc]
  exact j.trans (le_max_left ..)

theorem spread_square (h : Trace T D Z) (m : MeasurableSet K) (hl : l.1 ∈ Icc 0 T)
    (pp : 0 < p) (hp : p ≤ d/2) {b e : ℝ} (be : b ≤ e)
    (sub : S ⊆ contacts P K l Z d p (Icc b e)) :
    (p * (velocities R).real S)^2 ≤
      (e-b+2*p) * localDensity P K R (d/2) (2*(width P R D*p)) l := by
  let J := Icc (b-p) (e+p)
  let ν := (times T).restrict J
  have l₁ : ν.real univ ≤ e-b+2*p := by
    rw [show ν = (times T).restrict J from rfl,measureReal_restrict_apply MeasurableSet.univ,
      univ_inter,times,measureReal_restrict_apply measurableSet_Icc]
    refine (measureReal_mono (inter_subset_left (s:=J)) isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by linarith)
  let E := close P K l Z (d/2) (width P R D*p)
  let G := Prod.mk l ⁻¹' testing P K (d/2) (2*(width P R D*p))
  have gm : MeasurableSet G := (testing_meas P m _ _).preimage (measurable_const.prodMk measurable_id)
  have sub' : ∀ v ∈ S ∩ ball (0:R3) R, p ≤ ν.real ((fun s => (s,v)) ⁻¹' E) :=
    fun v hv => contact_duration h hl hp (mem_ball_zero_iff.mp hv.2).le (sub hv.1)
  have eq : (velocities R).real (S ∩ ball (0:R3) R) = (velocities R).real S := by
    rw [measureReal_def,measureReal_def,velocities,Measure.restrict_apply' measurableSet_ball,
      Measure.restrict_apply' measurableSet_ball,inter_assoc,inter_self]
  rw [←eq]
  have lp : 0 < e-b+2*p := by linarith
  refine (square_cost (ν':=velocities R) (close_meas P m l h.cont _ _) gm
    (fun _ _ _ => close_pair P) pp sub' l₁ lp).trans (mul_le_mul_of_nonneg_left ?_ lp.le)
  change (ν.prod (pairs R)).real G ≤ ((times T).prod (pairs R)).real G
  rw [show ν = (times T).restrict J from rfl,Measure.restrict_prod_eq_prod_univ,
    measureReal_restrict_apply gm]
  exact measureReal_mono inter_subset_left

end Exceptional
end
end CoulombR12
