import CoulombR12.ElasticRank.Eligible

/-! Integrate the launch time and match the original eleven-dimensional test measure. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticRank
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting Returns
open Exceptional (dPos)
variable {R p α : ℝ} {K : Set PhasePoint}
open RankTest
variable {u u' v' : R3} {q : Pair} {w₁ w₂ : R3} {p₁ p₂ : ℝ}
set_option maxHeartbeats 430000
attribute [local irreducible] rank RankTest.matrix

def pack (q : Test) : Point := (q.1.1.1,(q.1.1.2,q.2),q.1.2)

theorem pack_volume : MeasurePreserving pack volume volume := by
  have k : MeasurePreserving (fun a : (R3 × ℝ) × Pair => ((a.1.1,a.2),a.1.2)) volume volume :=
    (Chart.unassoc R3 Pair ℝ).comp (((MeasurePreserving.id (volume : Measure R3)).prod
      Measure.measurePreserving_swap).comp (Chart.assoc R3 ℝ Pair))
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod k).comp
    ((Chart.assoc ℝ (R3 × ℝ) Pair).comp
      ((Chart.assoc ℝ R3 ℝ).prod (MeasurePreserving.id (volume : Measure Pair))))

def trial (P : Density T) (K : Set PhasePoint) (R d p : ℝ) :=
  range P K R d ∩ {q | ‖F P q‖ ≤ p}

theorem trial_compact (P : Density T) (m : IsClosed K) (R d p : ℝ) :
    IsCompact (trial P K R d p) :=
  (compact_range P m R d).inter_right (isClosed_le (cont_F P).norm continuous_const)

theorem all_dates (P : Density T) (ht : 0 ≤ T) (m : IsClosed K)
    (h : Secants.Two P K) (l : Later P K) (R : ℝ) (hd : 0 < d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p ≤ δ →
      (tests T R d).real (pack ⁻¹' trial P K R d p) ≤ C * p^2 := by
  obtain ⟨δ,C,hδ,c,g⟩ := integrated P ht m h l R hd
  refine ⟨δ,volume.real (Icc 0 T)*C,hδ,by positivity,?_⟩
  intro p hp u
  let H := trial P K R d p
  have k : IsCompact H := trial_compact P m R d p
  have eq := pack_volume.measure_preimage k.measurableSet.nullMeasurableSet
  have b : (tests T R d).real (pack ⁻¹' H) ≤ volume.real H := by
    rw [CoulombR12.Units.tests_domain,measureReal_def,measureReal_def,← eq]
    exact ENNReal.toReal_mono (eq.trans_lt k.measure_lt_top).ne (Measure.restrict_le_self _)
  apply b.trans
  rw [Measure.volume_eq_prod]
  have f : (volume.prod volume) H ≠ ⊤ := k.measure_lt_top.ne
  obtain ⟨i,e⟩ := fibre_fubini k.measurableSet f
  rw [e,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc 0 T)
    (f:=fibre volume H) (by
      intro a ha
      have j : Prod.mk a ⁻¹' H = ∅ :=
        eq_empty_of_forall_notMem fun y hy => ha hy.1.1.1.1
      rw [fibre,j,measureReal_empty]),mul_assoc]
  have f₀ : IntegrableOn (fun _ : ℝ => C*p^2) (Icc 0 T) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply (setIntegral_mono_on i.integrableOn f₀ measurableSet_Icc ?_).trans_eq
  · rw [setIntegral_const,smul_eq_mul]
  intro a ha
  exact g _ ha p hp u (Prod.mk a ⁻¹' H)
    (k.measurableSet.preimage (measurable_const.prodMk measurable_id)) (fun _ hy => hy)

end
end CoulombR12.ElasticRank
