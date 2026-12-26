import CoulombR3.Section2.TowerTotal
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

variable {T : ℝ}

theorem upgrade (I : Initial) (P : First T) (ht : 0 < T) (he : P.f 0 = I.p) :
    ∃ U : ClassicalDensity T, U.f = P.f := by
  obtain ⟨m,b⟩ := initial_bounds I 2
  obtain ⟨_,j⟩ := global_bound P (M := m) (n := 2) (by rwa [he])
  have s := J.space j P.fc
  rw [S] at s
  have k := s.2.2
  rw [S] at k
  have reg : PhaseRegular T P.f :=
    ⟨fun t h => s.2.1 t h,k.1,fun t h => k.2.1 t h,k.2.2.cont⟩
  have H := P.shifted (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
  have eq : First.shift P 0 = P.f := by funext t; simp [First.shift]
  rw [eq,he] at H
  exact H.classical ht I.nn I.prob reg

def smoothSolution (P : ClassicalDensity T) : Prop :=
  ContDiffOn ℝ ∞ (uncurry P.f) (Icc 0 T ×ˢ univ) ∧
  ∀ t ∈ Icc 0 T, ∀ x u v : R3,
    ⟪fderiv ℝ (selfField P.f t) x u,v⟫ = ⟪u,fderiv ℝ (selfField P.f t) x v⟫

theorem from_data (I : Initial) (P : ClassicalDensity T) (ht : 0 < T)
    (he : P.f 0 = I.p) : smoothSolution P := by
  refine ⟨smooth P ht (by rw [he]; exact ⟨I.compact,I.smooth⟩),?_⟩
  intro t h x u v
  rw [(P.de t h x).fderiv]
  exact P.sym t h x u v

theorem unique (I : Initial) (P : ClassicalDensity T) (ht : 0 < T) (he : P.f 0 = I.p)
    (Q : First T) (hq : Q.f 0 = I.p) : ∀ t ∈ Icc 0 T, P.f t = Q.f t := by
  obtain ⟨U,hu⟩ := upgrade I Q ht hq
  rw [← hu] at hq ⊢
  exact classical_unique P U (he.trans hq.symm)

def gradient (f : ℝ → PhasePoint → ℝ) (t : ℝ) :=
  ⨆ x, ‖fderiv ℝ (selfField f t) x‖

/-- A single classical solution on a half-open interval, described on each
closed subinterval. Only first derivatives enter the hypotheses. -/
def extendible (I : Initial) : Prop :=
  ∀ {U : ℝ} (f : ℝ → PhasePoint → ℝ), 0 < U → f 0 = I.p →
    (∀ T : ℝ, 0 < T → T < U → ∃ P : First T, P.f = f) →
    (∃ R : ℝ, ∀ t ∈ Ico 0 U, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R) →
    IntegrableOn (gradient f) (Ico 0 U) volume →
    ∃ V : ℝ, U < V ∧ ∃ Q : ClassicalDensity V, smoothSolution Q ∧
      ∀ t ∈ Ico 0 U, Q.f t = f t

theorem continuation (I : Initial) : extendible I := by
  intro U f hu h0 hpre hs hi
  obtain ⟨R,hr⟩ := hs
  have getSolution (T : ℝ) (ht : 0 < T) (hle : T < U) :
      ∃ P : ClassicalDensity T, P.f = f := by
    obtain ⟨F,hF⟩ := hpre T ht hle
    obtain ⟨P,hP⟩ := upgrade I F ht (by rw [hF,h0])
    exact ⟨P,hP.trans hF⟩
  have pos (t : ℝ) (ht : t ∈ Ico 0 U) : 0 ≤ gradient f t := by
    obtain ⟨T,ha,hb⟩ := exists_between ht.2
    obtain ⟨P,hP⟩ := getSolution T (ht.1.trans_lt ha) hb
    have he : t ∈ Icc 0 T := ⟨ht.1,ha.le⟩
    rw [← hP]
    change 0 ≤ P.D₀ t
    rw [P.d_eq t he]
    exact (norm_nonneg (P.J t 0)).trans (le_ciSup
      (show BddAbove (Set.range fun x => ‖P.J t x‖) from
        ⟨P.M,by rintro _ ⟨x,rfl⟩; exact P.bj t he x⟩) 0)
  obtain ⟨V,hv,Q,hq,hall⟩ := Scaled.continuation I.compact I.smooth
    (U := U) (S := R) (A := ∫ t in Ico 0 U, gradient f t) (by
      intro ε hε
      obtain ⟨T,ha,hb⟩ := exists_between (max_lt hu (sub_lt_self U hε))
      obtain ⟨ht,hn⟩ := max_lt_iff.mp ha
      obtain ⟨P,hP⟩ := getSolution T ht hb
      refine ⟨T,ht.le,hb,hn,P,by rw [hP,h0],by rw [hP]; exact hr T ⟨ht.le,hb⟩,?_⟩
      rw [intervalIntegral.integral_of_le ht.le,show P.D₀ = gradient f by rw [← hP]; rfl]
      exact setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ico).mpr
        (Eventually.of_forall pos))
        (show Ioc 0 T ⊆ Ico 0 U from fun _ h => ⟨h.1.le,h.2.trans_lt hb⟩).eventuallySubset)
  refine ⟨V,hv,Q,from_data I Q (hu.trans hv) hq,?_⟩
  intro t ht
  obtain ⟨T,ha,hb⟩ := exists_between ht.2
  obtain ⟨P,hP⟩ := getSolution T (ht.1.trans_lt ha) hb
  exact (hall P hb.le (by rw [hP,h0]) t ⟨ht.1,ha.le⟩).trans (congrFun hP t)

/-- Proposition p:classical, including the field budget on the chosen window. -/
theorem proposition_classical (I : Initial) :
    (∃ T : ℝ, 0 < T ∧ ∃ P : ClassicalDensity T, P.f 0 = I.p ∧ smoothSolution P ∧
      (∀ Q : First T, Q.f 0 = I.p → ∀ t ∈ Icc 0 T, P.f t = Q.f t) ∧
      (∫ t in Icc 0 T, (t+T)*P.D₀ t) ≤ 1/16) ∧ extendible I :=
  ⟨⟨I.time,I.positive,I.solution,I.solution_initial,
    from_data I I.solution I.positive I.solution_initial,
    unique I I.solution I.positive I.solution_initial,I.field_budget⟩,continuation I⟩
end
end CoulombR3.Section2.Background.Picard.Tower
