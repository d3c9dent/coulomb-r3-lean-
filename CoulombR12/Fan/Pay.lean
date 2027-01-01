import CoulombR12.Fan.One
import CoulombR12.Returns.Dated

/-! An occupation bound with a restricted domain of dates and an arbitrary set of input points. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

section
variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
  {ν : Measure P} {μ : Measure Q} [SFinite ν] [SFinite μ]
  {E : Set (P × Q)} {I : Set Q} {G : Set P}

theorem restricted (m : MeasurableSet E) (i : MeasurableSet I) (f : μ I ≠ ⊤)
    (e : ∀ w ∈ E, w.2 ∈ I) (a : ∀ q ∈ I, ν.real ((fun p => (p,q)) ⁻¹' E) ≤ c)
    (b : (ν.prod μ) E ≠ ⊤) :
    (ν.prod μ).real E ≤ μ.real I * c := by
  obtain ⟨v,w⟩ := fibre_reverse m b
  rw [w]
  have k : Integrable (I.indicator (fun _ => c)) μ :=
    (integrable_indicator_iff i).mpr (integrableOn_const f)
  refine (integral_mono v k ?_).trans_eq ?_
  · intro y
    by_cases t : y ∈ I
    · rw [indicator_of_mem t]
      exact a y t
    · have d : (fun p => (p,y)) ⁻¹' E = ∅ :=
        eq_empty_of_forall_notMem fun x g => t (e (x,y) g)
      simp [d,t]
  · rw [integral_indicator i,setIntegral_const,smul_eq_mul]

theorem pay [IsFiniteMeasure ν] (m : MeasurableSet E) (i : MeasurableSet I)
    (f : μ I ≠ ⊤) (e : ∀ w ∈ E, w.2 ∈ I)
    (a : ∀ q ∈ I, ν.real ((fun p => (p,q)) ⁻¹' E) ≤ c)
    (hp : 0 < p) (g : ∀ x ∈ G, p ≤ μ.real (Prod.mk x ⁻¹' E)) :
    p * ν.real G ≤ μ.real I * c := by
  have b : (ν.prod μ) E ≠ ⊤ := by
    have r : E ⊆ univ ×ˢ I := fun w hw => ⟨trivial,e w hw⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono r)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) f
  exact (occupancy_cost m b hp g).2.trans (restricted m i f e a b)

theorem factor [IsFiniteMeasure ν] [IsFiniteMeasure μ] (m : MeasurableSet E)
    (i : MeasurableSet I) (e : ∀ w ∈ E, w.2 ∈ I)
    (a : ∀ q ∈ I, ν.real ((fun p => (p,q)) ⁻¹' E) ≤ c) :
    (ν.prod μ).real E ≤ μ.real I * c :=
  restricted m i (measure_ne_top _ _) e a (measure_ne_top _ _)

end

end
end CoulombR12.Fan
