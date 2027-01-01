import CoulombR12.Branch.Cut
import CoulombR3.Section2.PinDensity

/-! Freeze both spatial translations and then the first date. The input state remains a pair of the actual ATG ordinary pins. -/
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


instance instTime (a T : ℝ) : IsFiniteMeasure (times a T) := by
  unfold times; infer_instance

lemma vel_finite (h : 0 < R) : IsFiniteMeasure (velocities R) := by
  have := Fork.velocity_finite h
  unfold velocities; infer_instance

def make (x : PhasePoint) (s : ℝ) (e : ℝ × PhasePoint) : RoughPin × RoughPin :=
  ((s,x.1,e.2.1),(e.1,x.2,e.2.2))

def input (p : PhasePoint × ℝ × ℝ × PhasePoint) := make p.1 p.2.1 p.2.2

theorem order (a T : ℝ) (j : 0 < R) (m n : Measure R3) [SFinite m] [SFinite n] :
    MeasurePreserving input ((m.prod n).prod
      ((times a T).prod ((times a T).prod (velocities R))))
      ((FreePin.ref a T R m).prod (FreePin.ref a T R n)) := by
  let v := roughPinVelocityLaw R
  let τ := times a T
  have : IsFiniteMeasure v := Fork.velocity_finite j
  have e := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc τ τ (v.prod v))
  have q := ((Measure.measurePreserving_swap (μ:=τ.prod v) (ν:=τ.prod v)).comp
    (Fork.permute τ v τ v)).comp e
  have r := (Measure.measurePreserving_swap.comp (Fork.permute m (τ.prod v) n (τ.prod v))).comp
    ((MeasurePreserving.id (m.prod n)).prod q)
  have i (l : Measure R3) [SFinite l] :=
    (measurePreserving_prodAssoc τ l v).comp
      (((Measure.measurePreserving_swap (μ:=l) (ν:=τ)).prod (MeasurePreserving.id v)).comp
        (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc l τ v)))
  exact ((i m).prod (i n)).comp r

theorem slices {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {U : Set (RoughPin × RoughPin)}
    (j : 0 < R) (u : MeasurableSet U) (b : ∀ p ∈ U, p.1.1 ∈ Icc (-a) T)
    (g : ∀ x : PhasePoint, ∀ s ∈ Icc (-a) T,
      ((times a T).prod (velocities R)) (make x s ⁻¹' U) ≤ c₀) :
    ((FreePin.ref a T R m).prod (FreePin.ref a T R n)) U ≤ c₀*elapsed a T := by
  have o := order a T j m n
  have := vel_finite j
  rw [←o.measure_preimage u.nullMeasurableSet]
  have h := u.preimage o.measurable
  refine (Fork.rows h MeasurableSet.univ (fun _ _ => trivial)
    (c:=c₀*elapsed a T) ?_).trans_eq (by rw [measure_univ,mul_one])
  intro x _
  rw [←full_time]
  exact Fork.rows (h.preimage (measurable_const.prodMk measurable_id)) measurableSet_Icc
    (fun z hz => b (input (x,z)) hz) (g x)


end
end CoulombR12.Branch
