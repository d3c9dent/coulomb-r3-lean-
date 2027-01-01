import CoulombR12.Classical.Construction
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
open CoulombR3.Section2.Background.Picard
namespace CoulombR12.C11
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

open Box
variable {p : PhasePoint → ℝ} {R L T : ℝ} {f : ℝ → PhasePoint → ℝ}

theorem Regular.c1 (h : Regular p) : ContDiff ℝ 1 p := by
  obtain ⟨d,A,ha,b⟩ := h
  have lip : LipschitzWith ⟨A,ha⟩ (fderiv ℝ p) :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact b x y
  exact contDiff_one_iff_fderiv.mpr ⟨d,lip.continuous⟩

structure PhaseRegular (T : ℝ) (f : ℝ → PhasePoint → ℝ) : Prop where
  diff : ∀ t ∈ Icc 0 T, ∀ z, DifferentiableAt ℝ (f t) z
  cont : ContinuousOn (fun q : ℝ × PhasePoint => fderiv ℝ (f q.1) q.2) (Icc 0 T ×ˢ univ)
  lip : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x y,
    ‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ B * ‖x-y‖

theorem solve (a : Seed p R L) (h : Regular p) (ht : 0 ≤ T) (he : T ≤ radius R L) :
    ∃ f, Mild p R L T f ∧ PhaseRegular T f := by
  obtain ⟨f,b,D,B,u⟩ := construct a h ht he
  have v := joint u b.cont ht
  unfold Reg at u
  have z := u 0 ⟨le_rfl,ht⟩
  exact ⟨f,b,fun t hv x => ((u t hv).df x).differentiableAt,v,B*D,
    mul_nonneg (zero_le_one.trans z.pos) (zero_le_one.trans z.scale),fun t hv => (u t hv).lip⟩

theorem of_mild (H : Mild p R L T f) (ht : 0 < T)
    (hn : ∀ z, 0 ≤ p z) (hp : IsProbabilityMeasure (phaseDensity p))
    (hr : PhaseRegular T f) : ∃ P : Density T, P.f = f := by
  let d := fun t => fderiv ℝ (f t)
  have hd (t) (h : t ∈ Icc 0 T) (z) : HasFDerivAt (f t) (d t z) z :=
    (hr.diff t h z).hasFDerivAt
  obtain ⟨A,hA⟩ := derivative_box H.toCompactJet hd hr.cont
  obtain ⟨B,_,hB⟩ := hr.lip
  refine ⟨{
    f := f
    c₀ := max 1 (2*R)
    cf := max 1 (max L (max A B))
    hc₀ := le_max_left ..
    hcf := zero_lt_one.trans_le (le_max_left ..)
    fc := H.cont
    df := fun t z => (d t z).comp (transverse (vector f t z))
    derivative := fun t h => H.total h hd hr.cont
    vlasov := ?_
    phaseD := d
    phaseDeriv := hd
    derivBound := fun t h z => (hA.bd t h z).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
    nonneg := ?_
    bounded := fun t h z => (le_abs_self _).trans ((H.bd t h z).trans
      (le_max_of_le_right (le_max_left ..)))
    support := ?_
    prob := by rwa [H.initial ht.le]
    phaseC := hr.cont
    phaseLip := fun t h z w => (hB t h z w).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_of_le_right (le_max_right ..))) (norm_nonneg _))
    },rfl⟩
  · intro t h z
    simp [transverse,vector]
  · intro t h z
    rw [H.fixed t h]
    exact hn _
  · intro t h z hz
    have he := H.supp t h z hz
    rw [Prod.norm_def,max_le_iff] at he
    exact le_max_of_le_right (by linarith [he.1,he.2])


/-- The interval constructed here depends on compact support and the C¹ norm. -/
theorem local_classical (hs : HasCompactSupport p) (hc : Regular p)
    (hn : ∀ z, 0 ≤ p z) (hp : IsProbabilityMeasure (phaseDensity p)) :
    ∃ T : ℝ, 0 < T ∧ ∃ P : Density T, P.f 0 = p := by
  obtain ⟨R,L,a⟩ := seed_of_smooth hs hc.c1
  have t := positive R L
  obtain ⟨f,b,u⟩ := solve a hc t.le le_rfl
  obtain ⟨P,e⟩ := of_mild b t hn hp u
  exact ⟨_,t,P,by rw [e,b.initial t.le]⟩

structure Datum where
  p : PhasePoint → ℝ
  compact : HasCompactSupport p
  regular : Regular p
  nn : ∀ z, 0 ≤ p z
  prob : IsProbabilityMeasure (phaseDensity p)

namespace Datum
variable (I : Datum)
theorem c1 : ContDiff ℝ 1 I.p := I.regular.c1
theorem exists_local : ∃ T : ℝ, 0 < T ∧ ∃ P : Density T, P.f 0 = I.p :=
  local_classical I.compact I.regular I.nn I.prob
def time := I.exists_local.choose
theorem positive : 0 < I.time := I.exists_local.choose_spec.1
def solution : Density I.time := I.exists_local.choose_spec.2.choose
theorem solution_initial : I.solution.f 0 = I.p := I.exists_local.choose_spec.2.choose_spec
end Datum

end
end CoulombR12.C11
