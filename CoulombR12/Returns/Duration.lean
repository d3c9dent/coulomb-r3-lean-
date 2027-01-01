import CoulombR12.Returns.Outgoing
import CoulombR12.Returns.Motion

/-! From a spacetime volume to a hit at some time. The entire persistence
interval lies on the launch side of the hit, also at 0 and T. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns
abbrev Seed := Launch × Pair

def seeds (T R : ℝ) : Measure Seed := (launches T R).prod (pairs R)
instance finiteSeeds {T R : ℝ} : IsFiniteMeasure (seeds T R) := by unfold seeds; infer_instance

def observe (z : Seed) (t : ℝ) : Test := ((z.1,t),z.2)

def dated (d : ℝ) (A : Set Test) :=
  uncurry observe ⁻¹' (A ∩ (lag d ×ˢ (univ : Set Pair)))

theorem date_preserving (T R : ℝ) :
    MeasurePreserving (uncurry observe) ((seeds T R).prod (times T))
      ((observations T R).prod (pairs R)) := by
  let a := launches T R
  let b := times T
  let c := pairs R
  have i := measurePreserving_prodAssoc a c b
  have j := (MeasurePreserving.id a).prod (Measure.measurePreserving_swap (μ:=c) (ν:=b))
  have k := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc a b c)
  exact k.comp (j.comp i)

theorem date_meas {A : Set Test} (h : MeasurableSet A) (d : ℝ) :
    MeasurableSet (dated d A) :=
  (h.inter ((lag_meas d).prod MeasurableSet.univ)).preimage (date_preserving 1 1).measurable

theorem date_volume {A : Set Test} (h : MeasurableSet A) (T R d : ℝ) :
    ((seeds T R).prod (times T)).real (dated d A) = (tests T R d).real A := by
  unfold dated tests away
  rw [(date_preserving T R).measureReal_preimage
    (h.inter ((lag_meas d).prod MeasurableSet.univ)).nullMeasurableSet,
    Measure.restrict_prod_eq_prod_univ,measureReal_restrict_apply h]

/-- This estimate even allows a nonmeasurable set of admitting histories. -/
theorem duration_bound {T R d D : ℝ} {A : Set Test} {S : Set Seed}
    (h : MeasurableSet A) (hd : 0 ≤ D)
    (v : ∀ z ∈ S, ∃ a b : ℝ, 0 ≤ a ∧ b ≤ T ∧ D ≤ b-a ∧
      ∀ u ∈ Icc a b, d ≤ |u-z.1.1| ∧ observe z u ∈ A) :
    D * (seeds T R).real S ≤ (tests T R d).real A := by
  let f := fibre (times T) (dated d A)
  obtain ⟨i,e⟩ := fibre_fubini (μ:=seeds T R) (ν:=times T) (date_meas h d)
  rw [← date_volume h T R d,e]
  have sub : S ⊆ {z | D ≤ f z} := by
    intro z hz
    obtain ⟨a,b,ha,hb,g,m⟩ := v z hz
    have u : Icc a b ⊆ Prod.mk z ⁻¹' dated d A :=
      fun t ht => ⟨(m t ht).2,(m t ht).1,trivial⟩
    refine le_trans ?_ (measureReal_mono (μ:=times T) u)
    rw [times,measureReal_restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc ha hb),Real.volume_real_Icc]
    exact g.trans (le_max_left ..)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono sub) hd).trans ?_
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg) i _

theorem inward_interval {a t T d u : ℝ} (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (lag : d ≤ |t-a|) (hu : u ≤ d/2) :
    ∃ r b : ℝ, 0 ≤ r ∧ b ≤ T ∧ u ≤ b-r ∧
      ∀ s ∈ Icc r b, d/2 ≤ |s-a| ∧ |s-t| ≤ u := by
  rcases le_total a t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at lag
    refine ⟨t-u,t,by linarith [ha.1],ht.2,by linarith,?_⟩
    rintro s ⟨p,q⟩
    exact ⟨le_trans (by linarith : d/2 ≤ s-a) (le_abs_self _),abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at lag
  refine ⟨t,t+u,ht.1,by linarith [ha.2],by linarith,?_⟩
  rintro s ⟨p,q⟩
  exact ⟨le_trans (by linarith : d/2 ≤ -(s-a)) (neg_le_abs _),abs_le.mpr ⟨by linarith,by linarith⟩⟩

variable {T R d p c : ℝ} (P : Density T)

def duration (R d : ℝ) := min (d/2) (1/(1+2*(R+P.M*T)))

theorem duration_pos (hT : 0 ≤ T) (hR : 0 < R) (hd : 0 < d) : 0 < duration P R d := by
  have := P.m_nonneg
  unfold duration
  positivity

def visits (R d p : ℝ) := {z : Seed | z.1.1 ∈ Icc 0 T ∧
    ‖z.2.1‖ ≤ R ∧ ‖z.2.2‖ ≤ R ∧ ∃ t ∈ Icc 0 T,
      d ≤ |t-z.1.1| ∧ observe z t ∈ hit P p}

theorem visit_interval (hR : 0 < R) (hd : 0 < d) (hp : 0 < p) (h₁ : p ≤ 1)
    (z : Seed) (e : z ∈ visits P R d p) :
    ∃ a b : ℝ, 0 ≤ a ∧ b ≤ T ∧ duration P R d * p ≤ b-a ∧
      ∀ u ∈ Icc a b, d/2 ≤ |u-z.1.1| ∧ observe z u ∈ hit P (2*p) := by
  obtain ⟨hs,hv,hw,t,ht,hg,m⟩ := e
  have hT := ht.1.trans ht.2
  have g := duration_pos P hT hR hd
  have l := (mul_le_of_le_one_right g.le h₁).trans (min_le_left ..)
  obtain ⟨a,b,ha,hb,u,h⟩ := inward_interval hs ht hg l
  refine ⟨a,b,ha,hb,u,?_⟩
  intro r hr
  refine ⟨(h r hr).1,persist P hs ht (Icc_subset_Icc ha hb hr) hv hw m ?_⟩
  have := P.m_nonneg
  have w : 0 ≤ 2*(R+P.M*T) := by positivity
  have t₀ := (le_div_iff₀ (by positivity : 0 < 1+2*(R+P.M*T))).mp
    (show duration P R d ≤ 1/(1+2*(R+P.M*T)) from min_le_right ..)
  have k : 2*(R+P.M*T) * duration P R d ≤ 1 := by linarith
  apply (mul_le_mul_of_nonneg_left (h r hr).2 w).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hp.le k

def outgoing (W : Weights) (R d c p : ℝ) := visits P R d p ∩
  {z | c ≤ max (W.Γ (pre P z.1 z.2.1)) (W.Γ (pre P z.1 z.2.2))}

theorem outgoing_duration (W : Weights) (hT : 0 ≤ T) (hR : 0 < R)
    (hd : 0 < d) (hp : 0 < p) (h₁ : p ≤ 1) :
    duration P R d * p * (seeds T R).real (outgoing P W R d c p) ≤
      (tests T R (d/2)).real (one W P c (2*p)) := by
  apply duration_bound (one_meas ..) (mul_nonneg (duration_pos P hT hR hd).le hp.le)
  rintro z ⟨hv,hg⟩
  obtain ⟨a,b,ha,hb,i,j⟩ := visit_interval P hR hd hp h₁ z hv
  exact ⟨a,b,ha,hb,i,fun u hu => ⟨(j u hu).1,(j u hu).2,hg⟩⟩

end Returns
end
end CoulombR12
