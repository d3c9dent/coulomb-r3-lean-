import CoulombR12.Branch.Good

/-! Integrate the second pin time. Target sets are allowed to vary with this time and are charged at outer volume. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Branch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a b T s t x₀ C M A q N R D r δ η p c d : ℝ} {B : RoughSpatialField} {P : Density T}
    {Q : Set PhasePoint} {x v w z : R3}

    {k : RoughActualCut B (-a) T} {S : Set PhasePoint} {E : Set (ℝ × PhasePoint)}
    {K c₀ : ℝ≥0∞}

def elapsed (a T : ℝ) := ENNReal.ofReal (T - -a)

theorem full_time (a T : ℝ) : times a T (Icc (-a) T) = elapsed a T := by
  rw [times,Measure.restrict_apply_self,Real.volume_Icc]; rfl

theorem toll (reg : Tree.Regular B a T) (j : 0 < R) (g : Small B a T R K)
    (dp : 0 < δ) (du : δ ≤ 1) (m : MeasurableSet E)
    (u : ∀ z ∈ E, z.1 ∈ Icc (-a) T ∧ ‖z.2.1‖ ≤ R)
    (h : ∀ t (ht : t ∈ Icc (-a) T), ∃ Q : Set PhasePoint, volume Q ≤ c₀ ∧
      ∀ z, (t,z) ∈ E → k.cut ht z ∈ Q) :
    ((times a T).prod (velocities R)) E ≤
      K*ENNReal.ofReal δ + ENNReal.ofReal (factor B a T R * (δ^8)⁻¹)*c₀*elapsed a T := by
  have := Fork.velocity_finite j
  have : IsFiniteMeasure (velocities R) := by unfold velocities; infer_instance
  let W := E \ bad k δ
  have mw : MeasurableSet W := m.diff (bad_meas k δ)
  have sub : E ⊆ bad k δ ∪ W := by
    intro z e
    exact or_iff_not_imp_left.mpr fun f => ⟨e,f⟩
  refine (measure_mono sub).trans ((measure_union_le ..).trans
    (add_le_add (g k dp du) ?_))
  rw [←full_time]
  refine Fork.rows mw measurableSet_Icc (fun z hz => (u z hz.1).1) ?_
  intro t ht
  obtain ⟨Q,vol,b⟩ := h t ht
  exact (good (k:=k) reg ht j.le dp du
    (mw.preimage (measurable_const.prodMk measurable_id))
    (fun z hz => ⟨(u (t,z) hz.1).2,hz.2⟩) (fun z hz => b z hz.1)).trans
    (mul_le_mul_right vol _)


end
end CoulombR12.Branch
