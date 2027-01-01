import CoulombR12.Classical.Field

open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
open CoulombR3.Section2.Background.Picard
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

/-- The classical solution on the prescribed positive time window. -/
structure Density (T : ℝ) where
  f : ℝ → PhasePoint → ℝ
  c₀ : ℝ
  cf : ℝ
  hc₀ : 1 ≤ c₀
  hcf : 0 < cf
  fc : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)
  df : ℝ → PhasePoint → (ℝ × PhasePoint) →L[ℝ] ℝ
  derivative : ∀ t ∈ Ioo 0 T, ∀ z, HasFDerivAt (uncurry f) (df t z) (t,z)
  vlasov : ∀ t ∈ Ioo 0 T, ∀ z, df t z (1,z.2,selfField f t z.1) = 0
  phaseD : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ
  phaseDeriv : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (f t) (phaseD t z) z
  derivBound : ∀ t ∈ Icc 0 T, ∀ z, ‖phaseD t z‖ ≤ cf
  nonneg : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z
  bounded : ∀ t ∈ Icc 0 T, ∀ z, f t z ≤ cf
  support : ∀ t ∈ Icc 0 T, ∀ z, f t z ≠ 0 → ‖z.1‖ + ‖z.2‖ ≤ c₀
  prob : IsProbabilityMeasure (phaseDensity (f 0))
  phaseC : ContinuousOn (uncurry phaseD) (Icc 0 T ×ˢ univ)
  phaseLip : ∀ t ∈ Icc 0 T, ∀ z w, ‖phaseD t z - phaseD t w‖ ≤ cf * ‖z-w‖

namespace Density
variable {T : ℝ} (P : Density T)

theorem jet : CompactJet P.c₀ P.cf T P.f := by
  refine ⟨P.hcf.le,P.fc,fun t ht z => ?_,fun t ht z hz => ?_⟩
  · rw [Real.norm_of_nonneg (P.nonneg t ht z)]
    exact P.bounded t ht z
  · rw [Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg z.2))
      (le_add_of_nonneg_left (norm_nonneg z.1))).trans (P.support t ht z hz)

theorem jetD : CompactJet P.c₀ P.cf T P.phaseD :=
  P.jet.next P.phaseDeriv P.phaseC P.derivBound

def J := convK (liftK scalarK) P.phaseD
def Hess := convK (liftK (liftK scalarK)) (fun t => fderiv ℝ (P.phaseD t))
def D₀ (t : ℝ) := ⨆ x, ‖fderiv ℝ (selfField P.f t) x‖

theorem poisson_int {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (fun z : PhasePoint => P.f t z • coulombK (x-z.1)) := by
  have h := P.jet.int scalarK ht x
  refine (((flip_vol x).integrable_comp h.1).mpr h).congr (Eventually.of_forall fun z => ?_)
  simp only [comp_apply,term,flip_twice]
  rfl

theorem ce : ContinuousOn (uncurry (selfField P.f)) (Icc 0 T ×ˢ univ) := by
  rw [selfField_eq]
  exact P.jet.joint scalarK
theorem cj : ContinuousOn (uncurry P.J) (Icc 0 T ×ˢ univ) := P.jetD.joint _
theorem de (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (selfField P.f t) (P.J t x) x := by
  rw [selfField_eq]
  exact P.jet.deriv scalarK P.phaseDeriv P.jetD ht x
theorem dj (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) :
    HasFDerivAt (P.J t) (P.Hess t x) x :=
  convolution_hasFDerivAt P.jetD _ ht (P.phaseLip t ht) x
theorem sym (t : ℝ) (ht : t ∈ Icc 0 T) (x u v : R3) :
    ⟪P.J t x u,v⟫ = ⟪u,P.J t x v⟫ :=
  jacobian_sym P.jetD ht P.jet (P.phaseDeriv t ht) x u v

def M := max 0 (max (Jet.cap scalarK P.cf P.c₀) (max (Jet.cap (liftK scalarK) P.cf P.c₀)
    (2*Jet.cap (liftK scalarK) P.cf P.c₀)))
theorem be (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) : ‖selfField P.f t x‖ ≤ P.M := by
  rw [selfField_eq]
  exact (Jet.convolution_bound P.jet scalarK ht x).trans (le_max_of_le_right (le_max_left _ _))
theorem bj (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) : ‖P.J t x‖ ≤ P.M :=
  (Jet.convolution_bound P.jetD (liftK scalarK) ht x).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
theorem bh (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) : ‖P.Hess t x‖ ≤ P.M :=
  (convolution_bound_second P.jetD (liftK scalarK) ht (P.phaseLip t ht) x).trans
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

theorem d_eq (t : ℝ) (ht : t ∈ Icc 0 T) : P.D₀ t = ⨆ x, ‖P.J t x‖ := by
  unfold D₀
  simp_rw [(P.de t ht _).fderiv]

theorem bd (t : ℝ) (ht : t ∈ Icc 0 T) (x : R3) : ‖P.J t x‖ ≤ P.D₀ t := by
  rw [P.d_eq t ht]
  exact le_ciSup (show BddAbove (range fun x => ‖P.J t x‖) from
    ⟨P.M,by rintro _ ⟨y,rfl⟩; exact P.bj t ht y⟩) x

def positive {a : ℝ} (ha : 0 < a) (hat : a ≤ T) (ht : T ≤ 1)
    (budget : ∫ t in Icc 0 T, (t+a)*P.D₀ t ≤ 1/16) : PositiveData a T where
  ha := ha
  haT := hat
  hT := ht
  E := selfField P.f
  J := P.J
  Hess := P.Hess
  C := P.M
  D := P.D₀
  pos := le_max_left _ _
  nn t h := (norm_nonneg _).trans (P.bd t h 0)
  integrable := (sup_integrable (ha.le.trans hat) P.cj P.bj).congr_fun
    (fun t h => (P.d_eq t h).symm) measurableSet_Icc
  budget := budget
  ce := P.ce
  cj := P.cj
  de := P.de
  dj := P.dj
  be := P.be
  bj := P.bj
  bd := P.bd
  bh := P.bh
  sym := P.sym
  f := P.f
  c₀ := P.c₀
  cf := P.cf
  hc₀ := P.hc₀
  hcf := P.hcf
  fc := P.fc
  df := P.df
  derivative := P.derivative
  vlasov := P.vlasov
  phaseD := P.phaseD
  phaseDeriv := P.phaseDeriv
  derivBound := P.derivBound
  nonneg := P.nonneg
  bounded := P.bounded
  support := P.support
  prob := P.prob
  poisson _ h x := ⟨P.poisson_int h x,rfl⟩

def shorten {s : ℝ} (h : s ≤ T) : Density s where
  f := P.f
  c₀ := P.c₀
  cf := P.cf
  hc₀ := P.hc₀
  hcf := P.hcf
  fc := P.fc.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  df := P.df
  derivative t ht := P.derivative t ⟨ht.1, ht.2.trans_le h⟩
  vlasov t ht := P.vlasov t ⟨ht.1, ht.2.trans_le h⟩
  phaseD := P.phaseD
  phaseC := P.phaseC.mono (prod_mono (Icc_subset_Icc_right h) Subset.rfl)
  prob := P.prob
  phaseDeriv t ht := P.phaseDeriv t (Icc_subset_Icc_right h ht)
  derivBound t ht := P.derivBound t (Icc_subset_Icc_right h ht)
  nonneg t ht := P.nonneg t (Icc_subset_Icc_right h ht)
  bounded t ht := P.bounded t (Icc_subset_Icc_right h ht)
  support t ht := P.support t (Icc_subset_Icc_right h ht)
  phaseLip t ht := P.phaseLip t (Icc_subset_Icc_right h ht)

theorem small_window (ht : 0 < T) :
    ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ s ≤ 1 ∧
      (∫ t in Icc 0 s, (t+s)*P.D₀ t) ≤ 1/16 := by
  have hm : 0 ≤ P.M := le_max_left _ _
  let s := min T (min 1 (1/(32*(P.M+1))))
  have hs : 0 < s := by unfold s; positivity
  have hst : s ≤ T := min_le_left .. 
  have h1 : s ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have h2 : s * (32*(P.M+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨s,hs,hst,h1,?_⟩
  have hi : IntegrableOn P.D₀ (Icc 0 s) :=
    ((sup_integrable ht.le P.cj P.bj).congr_fun
      (fun t h => (P.d_eq t h).symm) measurableSet_Icc).mono_set (Icc_subset_Icc_right hst)
  have hmul : IntegrableOn (fun t => (t+s)*P.D₀ t) (Icc 0 s) :=
    hi.continuousOn_mul (continuousOn_id.add continuousOn_const) isCompact_Icc
  refine (setIntegral_mono_on hmul (integrableOn_const (C := 2*P.M)
    isCompact_Icc.measure_lt_top.ne) measurableSet_Icc ?_).trans ?_
  · intro t h
    have hu := Icc_subset_Icc_right hst h
    rw [P.d_eq _ hu]
    exact mul_le_mul (by linarith [h.2]) (ciSup_le (P.bj _ hu))
      ((norm_nonneg _).trans (le_ciSup (show BddAbove (range fun x => ‖P.J t x‖) from
        ⟨P.M,by rintro _ ⟨x,rfl⟩; exact P.bj _ hu x⟩) 0)) (by norm_num)
  · rw [setIntegral_const,Real.volume_real_Icc_of_le hs.le,smul_eq_mul]
    linarith

theorem has_background (ht : 0 < T) :
    ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : PositiveData s s, B.f = P.f ∧ B.E = selfField P.f := by
  obtain ⟨s,h,l,u,b⟩ := P.small_window ht
  exact ⟨s,h,l,(P.shorten l).positive h le_rfl u b,rfl,rfl⟩
end Density

/-- Inclusion of the classical backgrounds used in ATG, retaining their density. -/
def ofR3 {T : ℝ} (P : ClassicalDensity T) : Density T where
  f := P.f
  c₀ := P.c₀
  cf := P.cf
  hc₀ := P.hc₀
  hcf := P.hcf
  fc := P.fc
  df := P.df
  derivative := P.derivative
  vlasov := P.vlasov
  phaseD := P.phaseD
  phaseDeriv := P.phaseDeriv
  derivBound := P.derivBound
  nonneg := P.nonneg
  bounded := P.bounded
  support := P.support
  prob := P.prob
  phaseC := P.phaseC
  phaseLip t ht := Jet.mean (P.phaseDeriv2 t ht) (P.derivBound2 t ht)
end
end CoulombR12
