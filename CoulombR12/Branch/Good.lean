import CoulombR12.Branch.Bad

/-! Away from the discarded region, push the actual two singular translation densities through the two-velocity cut. Use outer volume for the target. -/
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


def factor (B : RoughSpatialField) (a T R : ℝ) :=
  let G := Real.exp (max 1 B.lip * (T - -a))
  let L := B.remainder * (T - -a) * Real.exp (3 * max 1 B.lip * (T - -a)) * (G^2+G)
  (12 * R * (1 + L) + 1)^3 * 1

theorem density (reg : Tree.Regular B a T) (ht : t ∈ Icc (-a) T) (rn : 0 ≤ R)
    (dp : 0 < δ) (du : δ ≤ 1) (m : MeasurableSet S)
    (u : ∀ z ∈ S, ‖z.1‖ ≤ R ∧ (t,z) ∉ bad k δ) :
    Measure.map (k.cut ht) ((velocities R).restrict S) ≤
      ENNReal.ofReal (factor B a T R * (δ^8)⁻¹) • volume := by
  have d := k.cut_good_density_bounded ht reg.origin reg.sym dp du (show (0:ℝ) ≤ 1 by norm_num)
    rn m (fun w hw => ⟨(expansion ht (u w hw).2).1,(expansion ht (u w hw).2).2.1,(u w hw).1⟩)
    (fun w hw => (expansion ht (u w hw).2).2.2)
  rw [←restrict_withDensity m] at d
  have g := roughCut_velocity_domination (R:=R) (show (0:ℝ) ≤ 1 by norm_num)
  rw [ENNReal.ofReal_one,one_smul] at g
  exact (Measure.map_mono (Measure.restrict_mono le_rfl g) (k.cut_measurable ht reg.origin)).trans d

theorem good (reg : Tree.Regular B a T) (ht : t ∈ Icc (-a) T) (rn : 0 ≤ R)
    (dp : 0 < δ) (du : δ ≤ 1) (m : MeasurableSet S)
    (u : ∀ z ∈ S, ‖z.1‖ ≤ R ∧ (t,z) ∉ bad k δ) (h : ∀ z ∈ S, k.cut ht z ∈ Q) :
    velocities R S ≤ ENNReal.ofReal (factor B a T R * (δ^8)⁻¹) * volume Q := by
  have d := Measure.le_iff'.mp (density reg ht rn dp du m u) Q
  rw [smul_apply,smul_eq_mul] at d
  refine le_trans (b:=((velocities R).restrict S) (k.cut ht ⁻¹' Q)) ?_
    ((Measure.le_map_apply (k.cut_measurable ht reg.origin).aemeasurable Q).trans d)
  rw [Measure.restrict_apply' m,inter_eq_self_of_subset_right (show S ⊆ k.cut ht ⁻¹' Q from fun z hz => h z hz)]


end
end CoulombR12.Branch
