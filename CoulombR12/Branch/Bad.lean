import CoulombR12.Tree.Field
import CoulombR12.Fork.Pins

/-! Two ordinary translations on a single branch. The intermediate hard jump and all three prescribed forces are frozen. Neither ordering of the dates is required. -/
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

def times (a T : ℝ) := (volume : Measure ℝ).restrict (Icc (-a) T)
def velocities (R : ℝ) := (roughPinVelocityLaw R).prod (roughPinVelocityLaw R)

def bad (k : RoughActualCut B (-a) T) (δ : ℝ) : Set (ℝ × PhasePoint) :=
  {p | (p.1 ∈ Icc (-a) T ∧ ∃ x : R3, x ≠ 0 ∧
    ‖fderiv ℝ (fun v => (k.parent v p.1).1) p.2.1 x‖ ≤ δ*‖x‖) ∨
    ‖p.2.1‖ ≤ δ ∨ ‖p.2.2‖ ≤ δ}

theorem bad_meas (k : RoughActualCut B (-a) T) (δ : ℝ) :
    MeasurableSet (bad k δ) :=
  ((k.badTime_measurable δ).preimage (measurable_fst.prodMk measurable_snd.fst)).union
    ((measurableSet_le measurable_snd.fst.norm measurable_const).union
      (measurableSet_le measurable_snd.snd.norm measurable_const))

def Small (B : RoughSpatialField) (a T R : ℝ) (K : ℝ≥0∞) :=
  ∀ (k : RoughActualCut B (-a) T) {δ : ℝ}, 0 < δ → δ ≤ 1 →
    ((times a T).prod (velocities R)) (bad k δ) ≤ K * ENNReal.ofReal δ

theorem small (reg : Tree.Regular B a T) (j : 0 < R) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ Small B a T R K := by
  obtain ⟨K,f,h⟩ := rough_actual_bad_cut_reference reg.origin j reg.sym
  refine ⟨K,f,?_⟩
  intro k δ dp du
  have c (u : R3) (t : ℝ) (m : t ∈ interior (Icc (-a) T)) :
      ContinuousAt (fun r => (r,(k.parent u r).1)) t :=
    continuousAt_id.prodMk_nhds
      ((((B.flow k.bridgeTime_mem k.bridgeForce_int).continuousOn
        (k.bridgePhase u)).continuousAt (mem_interior_iff_mem_nhds.mp m)).fst)
  refine h k dp du ?_ ?_
  · intro u t ht
    exact (reg.neg t ht (k.parent u t).1).comp (f:=fun r => (r,(k.parent u r).1)) (c u t
      (interior_mono (Icc_subset_Icc le_rfl reg.origin.2) ht))
  intro u t ht
  exact (reg.pos t ht (k.parent u t).1).comp (f:=fun r => (r,(k.parent u r).1)) (c u t
    (interior_mono (Icc_subset_Icc reg.origin.1 le_rfl) ht))

theorem expansion (ht : t ∈ Icc (-a) T) (h : (t,(v,w)) ∉ bad k δ) :
    δ ≤ ‖v‖ ∧ δ ≤ ‖w‖ ∧ ∀ u, δ*‖u‖ ≤ ‖fderiv ℝ (fun v => (k.parent v t).1) v u‖ := by
  refine ⟨le_of_not_ge fun e => h (.inr (.inl e)),le_of_not_ge fun e => h (.inr (.inr e)),?_⟩
  intro u
  by_cases e : u = 0
  · simp [e]
  exact le_of_not_ge fun z => h (.inl ⟨ht,u,e,z⟩)


end
end CoulombR12.Branch
