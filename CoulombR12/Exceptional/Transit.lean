import CoulombR12.Exceptional.SpreadPower
import CoulombR12.Exceptional.SmallU

/-! A changing phase section, pulled back to the common launch law by
the actual Vlasov flow. Fubini is performed before removing the spent time. -/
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

abbrev Site := Launch × R3
def site (P : Density T) (z : PhasePoint) (s : ℝ) : Site :=
  ((s,(P.move 0 s z).1),(P.move 0 s z).2)
def passage (P : Density T) (U : Set Site) := uncurry (site P) ⁻¹' U
def staying (P : Density T) (U : Set Site) (r : ℝ) :=
  {z | r ≤ (times T).real (site P z ⁻¹' U)}

instance area_finitePieces : SFinite (area T) := by unfold area; infer_instance

theorem site_preserves (P : Density T) :
    MeasurePreserving (uncurry (site P)) (volume.prod (times T)) ((area T).prod volume) := by
  have s : MeasurePreserving (fun e : ℝ × PhasePoint => (e.1,P.move 0 e.1 e.2))
      ((times T).prod volume) ((times T).prod volume) :=
    (MeasurePreserving.id (times T)).skew_product (g:=fun t => P.move 0 t)
      (P.move_cont continuous_const continuous_fst continuous_snd).measurable
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
        (P.move_preserves (left_mem_Icc.mpr (ht.1.trans ht.2)) ht).map_eq)
  have e := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (times T) (volume : Measure R3) (volume : Measure R3))
  exact e.comp (s.comp Measure.measurePreserving_swap)

variable {U : Set Site} {H : Set SpaceTime}

theorem passage_meas (P : Density T) (m : MeasurableSet U) :
    MeasurableSet (passage P U) := m.preimage (site_preserves P).measurable

theorem staying_meas (P : Density T) (m : MeasurableSet U) (r : ℝ) :
    MeasurableSet (staying P U r) :=
  measurableSet_le measurable_const (fibre_meas (times T) (passage_meas P m))

theorem site_volume (m : MeasurableSet U) (n : MeasurableSet H) (b : (area T) H ≠ ⊤)
    (cn : 0 ≤ C) (s : ∀ x ∈ U, x.1 ∈ H)
    (e : ∀ l ∈ H, volume (Prod.mk l ⁻¹' U) ≠ ⊤ ∧ volume.real (Prod.mk l ⁻¹' U) ≤ C) :
    ((area T).prod volume) U ≠ ⊤ ∧ ((area T).prod volume).real U ≤ (area T).real H * C := by
  have k : ((area T).prod volume) U ≤ (area T) H * ENNReal.ofReal C := by
    rw [Measure.prod_apply m,mul_comm,← setLIntegral_const,←lintegral_indicator n]
    apply lintegral_mono
    intro l
    by_cases h : l ∈ H
    · rw [indicator_of_mem h]
      exact (ENNReal.ofReal_toReal (e l h).1).symm.le.trans (ENNReal.ofReal_le_ofReal (e l h).2)
    have z : Prod.mk l ⁻¹' U = ∅ := eq_empty_of_forall_notMem fun v a => h (s (l,v) a)
    simp [z]
  have t := ENNReal.mul_ne_top b (ENNReal.ofReal_ne_top (r:=C))
  exact ⟨ne_top_of_le_ne_top t k,(ENNReal.toReal_mono t k).trans_eq (by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal cn]; rfl)⟩

theorem staying_bound (P : Density T) (m : MeasurableSet U) (n : MeasurableSet H)
    (b : (area T) H ≠ ⊤) (cn : 0 ≤ C) (s : ∀ x ∈ U, x.1 ∈ H)
    (e : ∀ l ∈ H, volume (Prod.mk l ⁻¹' U) ≠ ⊤ ∧ volume.real (Prod.mk l ⁻¹' U) ≤ C)
    (rp : 0 < r) :
    volume (staying P U r) ≠ ⊤ ∧ r * volume.real (staying P U r) ≤ (area T).real H * C := by
  obtain ⟨f,g⟩ := site_volume m n b cn s e
  have eq : (volume.prod (times T)) (passage P U) = ((area T).prod volume) U :=
    (site_preserves P).measure_preimage m.nullMeasurableSet
  obtain ⟨u,v⟩ := occupancy_cost (ν:=volume) (ν₀:=times T) (E:=passage P U)
    (U:=staying P U r) (passage_meas P m) (eq.trans_ne f) rp (fun _ h => h)
  rw [measureReal_def,measureReal_def,eq] at v
  exact ⟨u,v.trans g⟩

theorem staying_power (P : Density T) (m : MeasurableSet U) (n : MeasurableSet H)
    (b : (area T) H ≠ ⊤) (cn : 0 ≤ C) (s : ∀ x ∈ U, x.1 ∈ H)
    {α β γ G : ℝ} (pp : 0 < p) (x : (area T).real H ≤ G * p^α)
    (e : ∀ l ∈ H, volume (Prod.mk l ⁻¹' U) ≠ ⊤ ∧ volume.real (Prod.mk l ⁻¹' U) ≤ C*p^β) :
    volume (staying P U (p^γ)) ≠ ⊤ ∧
    volume.real (staying P U (p^γ)) ≤ G*C * p^(α+β-γ) := by
  obtain ⟨i,g⟩ := staying_bound P m n b (by positivity) s e (Real.rpow_pos_of_pos pp γ)
  refine ⟨i,le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos pp γ)⟩
  refine (g.trans (mul_le_mul_of_nonneg_right x (by positivity))).trans_eq ?_
  rw [Real.rpow_sub pp,Real.rpow_add pp]
  have := Real.rpow_pos_of_pos pp γ
  field_simp

end Exceptional
end
end CoulombR12
