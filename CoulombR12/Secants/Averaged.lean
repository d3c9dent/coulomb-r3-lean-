import CoulombR12.Secants.Cross

/-! Two-flight bound on every compact range satisfying the rank-two hypothesis. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Secants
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
open Shooting
open Exceptional (global_taylor Taylor Taylor_nn dPos dPos_deriv)
open Returns
variable {α p q R : ℝ} {h : PhasePoint}

variable {K : Set PhasePoint} {C : ℝ} {A : Set Test}
open Returns.Overlap (Family common common_meas)
open CoulombR12.Units (tests_domain domain_meas)

lemma four (hp : 0 < p) : cost (4*p) ≤ 256 * cost p := by
  unfold cost
  rw [Real.log_mul (by norm_num) hp.ne',mul_pow]
  have e : |Real.log 4| ≤ 3 := by
    rw [abs_of_pos (Real.log_pos (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have h : 1 + |Real.log 4 + Real.log p| ≤ 4*(1+|Real.log p|) := by
    linarith [abs_add_le (Real.log 4) (Real.log p),abs_nonneg (Real.log p)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (4:ℝ)^3*p^3)).trans_eq (by ring)

theorem cover (R : ℝ) (ep : 0 < ε) :
    ∃ I : Finset R3, ∀ x ∈ ball (0:R3) R, ∃ u ∈ I, x ∈ ball u (ε/2) := by
  obtain ⟨I,h⟩ := (isCompact_closedBall (0:R3) R).elim_finite_subcover
    (fun x => ball x (ε/2)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos ep)⟩)
  refine ⟨I,fun x hx => ?_⟩
  obtain ⟨u,a,b⟩ := mem_iUnion₂.mp (h (ball_subset_closedBall hx))
  exact ⟨u,a,b⟩

lemma cover_bound (P : Density T) (m : IsClosed K) (d p : ℝ) {I : Finset R3}
    (i : ∀ x ∈ ball (0:R3) R, ∃ u ∈ I, x ∈ ball u (ε/2))
    (l : ∀ u w : R3, (tests T R d).real
      (common (family P m u ε) (family P m w ε) p) ≤ C) :
    (tests T R d).real (restricted P K p) ≤ I.card * (I.card * C) := by
  let G (u w : R3) := common (family P m u ε) (family P m w ε) p
  have sub : restricted P K p ∩ Units.domain T R d ⊆
      ⋃ u ∈ I, ⋃ w ∈ I, G u w := by
    rintro ⟨q,v,z⟩ ⟨⟨t,a,b⟩,_,j,k⟩
    obtain ⟨u,hu,vu⟩ := i _ j
    obtain ⟨w,hw,zw⟩ := i _ k
    exact mem_iUnion₂.mpr ⟨u,hu,mem_iUnion₂.mpr ⟨w,hw,t,⟨a,vu⟩,b,zw⟩⟩
  have e : (tests T R d).real (restricted P K p) =
      (tests T R d).real (restricted P K p ∩ Units.domain T R d) := by
    rw [tests_domain,measureReal_def,measureReal_def,
      Measure.restrict_apply (restricted_meas P m.measurableSet p),
      Measure.restrict_apply ((restricted_meas P m.measurableSet p).inter (domain_meas ..)),
      inter_assoc,inter_self]
  rw [e]
  apply (measureReal_mono (μ:=tests T R d) sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le I _).trans
  have h (u : R3) : (tests T R d).real (⋃ w ∈ I, G u w) ≤ I.card*C := by
    apply (measureReal_biUnion_finset_le I _).trans
    exact (Finset.sum_le_sum (fun w _ => l u w)).trans_eq (by simp)
  exact (Finset.sum_le_sum (fun u _ => h u)).trans_eq (by simp)

/-- The two-flight integral at separated lags, with the borderline logarithm.
The closed set K is a constraint on the two preimages at time zero. -/
theorem averaged (P : Density T) (ht : 0 ≤ T) (h : Two P K) (m : IsClosed K)
    (R : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
      (tests T R d).real (restricted P K p) ≤ C * cost p := by
  obtain ⟨ε,C,e,c,s⟩ := sum P ht h m R hd
  obtain ⟨I,i⟩ := cover R e
  refine ⟨I.card * (I.card * (8*(volume.real (bases T R)*(C*256)))),by positivity,?_⟩
  intro p hp
  have l := cover_bound P m d p i
    (fun u w => cross P m e hp c u w (fun a ha x v z k => s a ha x v z k _ (by positivity)))
  apply l.trans
  simp only [mul_assoc]
  gcongr
  exact four hp

end
end CoulombR12.Secants
