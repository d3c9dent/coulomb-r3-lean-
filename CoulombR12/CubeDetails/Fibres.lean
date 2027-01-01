import CoulombR12.CubeDetails.Grid

/-! Fubini for the velocity volumes in prescribed cubes. The countably many terms form an absolutely summable series in each fibre. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CubeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

variable (F G : Family X) (p R : ℝ) (w : Index)

/-- Restrict the velocity by both its admissible range and the terminal cube. -/
def cell (j : Index) : Set (X × R3) :=
  F.domain ∩ (cube p ∘ F.target) ⁻¹' {j}

def weight (j : Index) (q : X) := fibre (velocities R) (cell F p j) q

def relation (j : Index) : Set (X × Pair) :=
  {a | (a.1,a.2.1) ∈ cell F p j ∧ (a.1,a.2.2) ∈ cell G p (j+w)}

def sameShift : Set (X × Pair) := ⋃ j, relation F G p w j

theorem cell_m (j : Index) : MeasurableSet (cell F p j) :=
  F.measurable.inter ((measurable_cube p).comp F.map (measurableSet_singleton j))

theorem weight_m (j : Index) : Measurable (weight F p R j) :=
  fibre_meas _ (cell_m F p j)

theorem relation_m (j : Index) : MeasurableSet (relation F G p w j) :=
  ((cell_m F p j).preimage (measurable_fst.prodMk measurable_snd.fst)).inter
    ((cell_m G p (j+w)).preimage (measurable_fst.prodMk measurable_snd.snd))

theorem shift_m : MeasurableSet (sameShift F G p w) :=
  MeasurableSet.iUnion (relation_m F G p w)

theorem disjoint (q : X) : Pairwise (Disjoint on
    fun j => (Prod.mk q) ⁻¹' relation F G p w j) := by
  intro j l ne
  apply Set.disjoint_left.mpr
  intro y a b
  exact ne (Eq.trans (show cube p (F.target (q,y.1)) = j from a.1.2).symm b.1.2)

theorem shifted_sum (q : X) :
    HasSum (fun j => weight F p R j q * weight G p R (j+w) q)
      (fibre (pairs R) (sameShift F G p w) q) := by
  let E := fun j => (Prod.mk q) ⁻¹' relation F G p w j
  have m (j) : MeasurableSet (E j) :=
    (relation_m F G p w j).preimage (measurable_const.prodMk measurable_id)
  have eq (j) : (pairs R (E j)).toReal = weight F p R j q * weight G p R (j+w) q := by
    change ((velocities R).prod (velocities R)
      ((Prod.mk q ⁻¹' cell F p j) ×ˢ (Prod.mk q ⁻¹' cell G p (j+w)))).toReal = _
    rw [Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  have a : pairs R (⋃ j, E j) = ∑' j, pairs R (E j) :=
    measure_iUnion (disjoint F G p w q) m
  have b := ENNReal.hasSum_toReal (show ∑' j, pairs R (E j) ≠ ⊤ by
    rw [← a]; exact measure_ne_top _ _)
  simp_rw [eq] at b
  rw [fibre,measureReal_def,sameShift,preimage_iUnion]
  change HasSum _ (pairs R (⋃ j, E j)).toReal
  rw [a,ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  simpa only [eq] using b

theorem cross_fubini :
    Integrable (fun q => ∑' j, weight F p R j q * weight G p R (j+w) q) μ ∧
    (μ.prod (pairs R)).real (sameShift F G p w) =
      ∫ q, ∑' j, weight F p R j q * weight G p R (j+w) q ∂μ := by
  simp_rw [(shifted_sum F G p R w _).tsum_eq]
  exact fibre_fubini (shift_m F G p w)

end
end CoulombR12.CubeDetails
