import CoulombR12.Initial.Restriction

/-! An explicit restriction to the initial interval. This lets us
reuse the initial kernels of ATG without assuming its field estimate
at a positive fraction of the original time horizon. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}

def original (B : IntervalBackground) : ExtendedBackground where
  toVlasovBackground := base B
  Tbar := length B
  hTbar := pos B
  hTbar_le := le_rfl
  D0 := rate B
  hD0_nn t := by unfold rate; split <;> simp [B.hL0]
  hD0_zero t h := ite_eq_left h
  hD0_int := (integrableOn_const (μ:=volume) (s:=Icc (0:ℝ) (length B)) (C:=B.L0)).congr_fun
    (fun _ ht => (eq B ht.1).symm) measurableSet_Icc
  hE_lip_D0 t ht := by rw [eq B ht.1]; exact B.hE_lip t (sub B ht)
  hfield := small B
  Ψ := B.Ψ
  hΨ_meas := B.hΨ_meas
  hΨ0_joint_meas := B.hΨ0_joint_meas
  hΨ_self := B.hΨ_self
  hΨ_zero t ht := B.hΨ_zero t (sub B ht)
  hΨ_comp t ht u hu := B.hΨ_comp t (sub₂ B ht) u (sub₂ B hu)
  hΨ_cont_pos t ht z := (B.hΨ_cont_pos t (sub₂ B ht) z).mono (sub₂ B)
  hΨ_cont_vel t ht z := (B.hΨ_cont_vel t (sub₂ B ht) z).mono (sub₂ B)
  hΨ_ode_pos t ht u hu := B.hΨ_ode_pos t (sub₂ B ht) u (sub₂ B hu)
  hΨ_ode_vel t ht u hu := B.hΨ_ode_vel t (sub₂ B ht) u (sub₂ B hu)
  fExt := B.fExt
  hfExt_meas := B.hfExt_meas
  hfExt_nn t ht := B.hfExt_nn t (sub₂ B ht)
  hfExt_bound t ht := B.hfExt_bound t (sub₂ B ht)
  hfExt_support t ht := B.hfExt_support t (sub₂ B ht)
  hΨ_transport t ht := B.hΨ_transport t (sub₂ B ht)

def law (B : IntervalBackground) := phaseDensity (B.f 0)
scoped instance probability (B : IntervalBackground) : IsProbabilityMeasure (law B) :=
  B.hf_prob 0 ⟨le_rfl,B.hT.le⟩

theorem same_law (B : IntervalBackground) : Start.law (original B) = law B := rfl
theorem same_iid (B : IntervalBackground) (n : ℕ) :
    Start.iid (original B) (Fin n) = samples B (Fin n) := rfl

theorem support (B : IntervalBackground) : ∀ᵐ z ∂law B, ‖z.1‖+‖z.2‖ ≤ B.C0 :=
  Start.supported_ae (original B)

def regular (B : IntervalBackground) (y : State n) :=
  (∀ i, ‖(y i).1‖+‖(y i).2‖ ≤ B.C0) ∧ Injective (fun i => (y i).1)

theorem regular_ae (B : IntervalBackground) (n : ℕ) :
    ∀ᵐ y ∂samples B (Fin n), regular B y :=
  Start.regular_ae (original B) (Fin n)

theorem usual (B : IntervalBackground) (p : LocalTestParams) (ap : 0 < A) (bp : 0 < b)
    (dp : 0 < D) (du : D < 1/10) (k : ℕ) :
    High B (fun _ => Start.Outcome (original B) p A b D k) :=
  Stop.start_rate (original B) p ap bp dp du.le k

theorem probe_law (B : IntervalBackground) (β : ℝ) (p : 0 < γ) (q : γ < 1/20) :
    ∃ c, 0 < c ∧ High B (fun n => probeGood (trial B n) (bulkKStar β) c (dyadicScaleCount n γ)
      (dyadicScaleList n γ)) := by
  obtain ⟨c,h,l,v⟩ := proposition_1_3.{0} B.toVlasovBackground (bulkKStar β) γ p q
  refine ⟨c,h,High.success (Decay.exponential p) ?_⟩
  filter_upwards [eventually_ge_atTop l,eventually_gt_atTop (1:ℕ)] with n m e
  exact v n m (trial B n) _ (Stop.dyadic_count e p q) _ (dyadicScale_mem_scaleRange e p.le)

end
end CoulombR12.Initial
