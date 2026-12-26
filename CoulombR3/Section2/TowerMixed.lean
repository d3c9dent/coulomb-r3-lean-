import CoulombR3.Section2.TowerCommute
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

variable {T R : ℝ} {f : ℝ → PhasePoint → Y}
  [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]

theorem Q.dx (h : Q n T f) (ht : 0 < T) (b : CompactJet R C T f) :
    Q n T (fun t => fderiv ℝ (f t)) := by
  have sp (k : ℕ) : S k T (fun t => fderiv ℝ (f t)) := by
    have hh := h.space (k+1)
    rw [S] at hh
    exact hh.2.2
  induction n generalizing f C with
  | zero => exact sp
  | succ n ih =>
    obtain ⟨a,d,e,j⟩ := h
    obtain ⟨M,m⟩ := time_box ht b e (j.space 0).cont
    refine ⟨sp,_,commute b m e (a 1) (j.space 1),ih j m ?_⟩
    intro k
    have hh := j.space (k+1)
    rw [S] at hh
    exact hh.2.2

theorem S.field (h : S n T f) (b : CompactJet R C T f) (A : R3 →L[ℝ] Y →L[ℝ] Z) :
    S n T (convK A f) := by
  induction n generalizing Y Z C with
  | zero => rw [S]; exact b.joint A
  | succ n ih =>
    rw [S] at h
    have df := fun t ht x => (h.2.1 t ht x).hasFDerivAt
    obtain ⟨M,m⟩ := derivative_box b df h.2.2.cont
    exact buildS (b.joint A) (fun t ht => (Scaled.raiseC b (le_max_left C M)).deriv A df
      (Scaled.raiseC m (le_max_right C M)) ht) (ih h.2.2 m (liftK A))

theorem Q.field (h : Q n T f) (ht : 0 < T) (b : CompactJet R C T f)
    (A : R3 →L[ℝ] Y →L[ℝ] Z) : Q n T (convK A f) := by
  induction n generalizing f C with
  | zero => exact fun k => (h.space k).field b A
  | succ n ih =>
    obtain ⟨a,d,e,j⟩ := h
    obtain ⟨M,m⟩ := time_box ht b e (j.space 0).cont
    refine ⟨fun k => (a k).field b A,_,?_,ih j m⟩
    intro t ht' x
    have hi := Ioo_subset_Icc_self ht'
    have hn := Ioo_mem_nhds ht'.1 ht'.2
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r => term A f r x) (F' := fun r => term A d r x) hn
      (Eventually.mono hn (fun r hr => b.meas A (Ioo_subset_Icc_self hr) x))
      (b.int A hi x) (m.meas A hi x)
      (Eventually.of_forall fun z r hr => m.dom A (Ioo_subset_Icc_self hr) (by simp : dist x x ≤ 1) z)
      (major_int R _ x) (Eventually.of_forall ?_)).2
    intro z r hr
    exact (A (coulombK z.1)).hasFDerivAt.comp_hasDerivAt r (e r hr (flipAt x z))

theorem mixed (P : ClassicalDensity T) (ht : 0 < T) (hp : Jet.Smooth (P.f 0)) (k : ℕ) :
    Q k T P.f := by
  have sp (i : ℕ) : S i T P.f := by
    obtain ⟨_,b⟩ := of_smooth hp i
    obtain ⟨_,j⟩ := global_bound (first P) b
    exact J.space j P.fc
  induction k with
  | zero => exact sp
  | succ k ih =>
    have hf : Q k T (selfField P.f) := by
      rw [selfField_eq]
      exact ih.field ht P.jet scalarK
    let A := (inl ℝ R3 R3).comp (snd ℝ R3 R3)
    have v : Q k T (Box.vector P.f) := by
      have eq : Box.vector P.f = fun t z => A z + inr ℝ R3 R3 (selfField P.f t (fst ℝ R3 R3 z)) := by
        funext t z
        simp [A,Box.vector]
      rw [eq]
      exact (steady k A.contDiff).plus (hf.pre _ _)
    refine ⟨sp,_,?_,(ih.dx ht P.jet).bil v (-(ContinuousLinearMap.id ℝ (PhasePoint →L[ℝ] ℝ)))⟩
    intro t he z
    have h1 := (P.derivative t he z).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
    have h2 : HasFDerivAt (P.f t) ((P.df t z).comp (inr ℝ ℝ PhasePoint)) z :=
      (P.derivative t he z).comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
    change HasDerivAt _ (-(fderiv ℝ (P.f t) z (Box.vector P.f t z))) t
    rw [h2.fderiv]
    have eq : P.df t z (1,0) = -(P.df t z (0,Box.vector P.f t z)) := by
      rw [eq_neg_iff_add_eq_zero,← map_add]
      simpa [Box.vector] using P.vlasov t he z
    exact eq ▸ h1
end
end CoulombR3.Section2.Background.Picard.Tower
