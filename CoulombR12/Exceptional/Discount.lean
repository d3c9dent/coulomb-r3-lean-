import CoulombR12.Exceptional.Transit

/-! Construction and volume of the exceptional set from the shared section.
The latter may already be the union over all the local time windows. -/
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
variable {U : Set Site} {M : ℝ}

def high (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) :=
  level P K R (d/2) (radius P R D p) (p^(1.98:ℝ))
def middle (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) :=
  level P K R (d/2) (radius P R D p) (p^(2.01:ℝ)) \ high P K R d D p
def limited (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (U : Set Site) :=
  U ∩ (middle P K R d D p ×ˢ (univ : Set R3))
def discarded (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (U : Set Site) :=
  dwell P (high P K R d D p) (p^(0.000001:ℝ)) ∪
    staying P (limited P K R d D p U) (p^(0.000001:ℝ))

theorem middle_meas (P : Density T) (m : MeasurableSet K) (R d D p : ℝ) :
    MeasurableSet (middle P K R d D p) :=
  (level_meas P m _ _ _ _).diff (level_meas P m _ _ _ _)

theorem limited_meas (P : Density T) (m : MeasurableSet K) (R d D p : ℝ)
    (j : MeasurableSet U) : MeasurableSet (limited P K R d D p U) :=
  j.inter ((middle_meas P m R d D p).prod MeasurableSet.univ)

theorem discarded_meas (P : Density T) (m : MeasurableSet K) (R d D p : ℝ)
    (j : MeasurableSet U) : MeasurableSet (discarded P K R d D p U) :=
  (dwell_meas P (level_meas P m _ _ _ _) _).union
    (staying_meas P (limited_meas P m R d D p j) _)

theorem middle_low (e : l ∈ middle P K R d D p) :
    localDensity P K R (d/2) (radius P R D p) l ≤ p^(1.98:ℝ) :=
  le_of_not_gt fun g => e.2 ⟨g.le,e.1.2⟩

def SharedBound (P : Density T) (K : Set PhasePoint) (R d D p C : ℝ) (U : Set Site) : Prop :=
  ∀ l ∈ middle P K R d D p, volume (Prod.mk l ⁻¹' U) ≠ ⊤ ∧
    volume.real (Prod.mk l ⁻¹' U) ≤ C * p^(1.07995:ℝ)

def TotalBound (P : Density T) (K : Set PhasePoint) (R d D p M : ℝ) : Prop :=
  (tests T R (d/2)).real (restricted P K (radius P R D p)) ≤ M * p^(2.999:ℝ)

theorem discard_bound (P : Density T) (M C : ℝ) (mn : 0 ≤ M) (cn : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Set PhasePoint), MeasurableSet K →
    ∀ (U : Set Site), MeasurableSet U → ∀ (R d D p : ℝ), 0 < p → p ≤ 1 →
      TotalBound P K R d D p M → SharedBound P K R d D p C U →
        volume (discarded P K R d D p U) ≠ ⊤ ∧
        volume.real (discarded P K R d D p U) ≤ B * p^(2.03:ℝ) := by
  obtain ⟨A,ap,h⟩ := dwell_power P
  obtain ⟨_,_,i⟩ := time_in_set P
  refine ⟨A*M^2 + M*C,by positivity,?_⟩
  intro K m U j R d D p pp pu total shared
  obtain ⟨u,v⟩ := two_levels m pp total
  have a := (level_volume P m R (d/2) (radius P R D p)
    (Real.rpow_pos_of_pos pp (1.98:ℝ))).1
  have b := (level_volume P m R (d/2) (radius P R D p)
    (Real.rpow_pos_of_pos pp (2.01:ℝ))).1
  have w := h _ (level_meas P m _ _ _ _) a p _ 0.000001 M pp u
  have f := (i _ (level_meas P m _ _ _ _) a _ (Real.rpow_pos_of_pos pp (0.000001:ℝ))).2.1
  have s : middle P K R d D p ⊆
      level P K R (d/2) (radius P R D p) (p^(2.01:ℝ)) := sdiff_subset
  have k := (measureReal_mono s b).trans v
  have e (l : Launch) (hl : l ∈ middle P K R d D p) :
      volume (Prod.mk l ⁻¹' limited P K R d D p U) ≠ ⊤ ∧
      volume.real (Prod.mk l ⁻¹' limited P K R d D p U) ≤ C * p^(1.07995:ℝ) := by
    have et : Prod.mk l ⁻¹' limited P K R d D p U = Prod.mk l ⁻¹' U := by
      ext y
      exact ⟨fun e => e.1,fun e => ⟨e,hl,trivial⟩⟩
    rw [et]
    exact shared l hl
  obtain ⟨g,y⟩ := staying_power (γ:=0.000001) P (limited_meas P m R d D p j)
    (middle_meas P m _ _ _ _) (ne_top_of_le_ne_top b (measure_mono s)) cn
    (fun _ z => z.2.1) pp k e
  refine ⟨(measure_union_lt_top f.lt_top g.lt_top).ne,?_⟩
  rw [discarded,add_mul]
  refine (measureReal_union_le _ _).trans (add_le_add (w.trans ?_) (y.trans ?_))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge pp pu (by norm_num)) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge pp pu (by norm_num)) (by positivity)

def missed (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (U : Set Site) (z : PhasePoint) :=
  track P (high P K R d D p) z ∪ (site P z ⁻¹' limited P K R d D p U)

theorem missed_time {z : PhasePoint} (hz : z ∉ discarded P K R d D p U) :
    (times T).real (missed P K R d D p U z) ≤ 2 * p^(0.000001:ℝ) := by
  rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add
    (le_of_not_ge fun a => hz (Or.inl a)) (le_of_not_ge fun a => hz (Or.inr a)))

end Exceptional
end
end CoulombR12
