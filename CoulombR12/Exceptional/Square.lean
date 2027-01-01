import CoulombR12.Exceptional.LocalDensity

/-! A real-valued two-moment estimate, including arbitrary outer sets of
admissible velocities. -/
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


section CS
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure X} {ν' : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure ν']

theorem square_sum {f g : X → ℝ} (i : Integrable f ν) (j : Integrable g ν)
    (h : ∀ᵐ x ∂ν, f x ^ 2 ≤ g x) (l : ν.real univ ≤ L) (lp : 0 < L) :
    (∫ x, f x ∂ν) ^ 2 ≤ L * ∫ x, g x ∂ν := by
  let A := ∫ x, f x ∂ν
  let c := A/L
  have m := integral_mono_ae (i.const_mul (2*c)) (j.add (integrable_const (c^2)))
    (h.mono fun x hx => by change 2*c*f x ≤ g x + c^2; linarith [sq_nonneg (f x - c)])
  simp only [integral_const_mul,Pi.add_apply,integral_add j (integrable_const _),
    integral_const,smul_eq_mul] at m
  have b : 2*c*A ≤ (∫ x, g x ∂ν) + L*c^2 :=
    m.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right l (sq_nonneg _)))
  have e : c * L = A := div_mul_cancel₀ _ lp.ne'
  change A^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left b lp.le, congrArg (fun x => x*A) e,
    congrArg (fun x => x*x) e]

/-- The second moment is controlled by a two-velocity event. -/
theorem section_square {H : Set (X × Y)} {G : Set (X × (Y × Y))}
    (m : MeasurableSet H) (n : MeasurableSet G)
    (s : ∀ x y z, (x,y) ∈ H → (x,z) ∈ H → (x,y,z) ∈ G)
    (l : ν.real univ ≤ L) (lp : 0 < L) :
    ((ν.prod ν').real H)^2 ≤ L * (ν.prod (ν'.prod ν')).real G := by
  obtain ⟨i,e⟩ := fibre_fubini (μ:=ν) (ν:=ν') m
  obtain ⟨j,d⟩ := fibre_fubini (μ:=ν) (ν:=ν'.prod ν') n
  rw [e,d]
  refine square_sum i j (Eventually.of_forall ?_) l lp
  intro x
  have u : (Prod.mk x ⁻¹' H) ×ˢ (Prod.mk x ⁻¹' H) ⊆ Prod.mk x ⁻¹' G :=
    fun yz h => s _ _ _ h.1 h.2
  unfold fibre
  rw [sq,←measureReal_prod_prod]
  exact measureReal_mono u

theorem square_cost {H : Set (X × Y)} {G : Set (X × (Y × Y))} {Z : Set Y}
    (m : MeasurableSet H) (n : MeasurableSet G)
    (s : ∀ x y z, (x,y) ∈ H → (x,z) ∈ H → (x,y,z) ∈ G)
    (hp : 0 < p) (a : ∀ y ∈ Z, p ≤ ν.real ((fun x => (x,y)) ⁻¹' H))
    (l : ν.real univ ≤ L) (lp : 0 < L) :
    (p * ν'.real Z)^2 ≤ L * (ν.prod (ν'.prod ν')).real G := by
  have h := (occupancy_cost (ν:=ν') (ν₀:=ν)
    (m.preimage measurable_swap) (measure_ne_top _ _) hp a).2
  rw [Measure.measurePreserving_swap.measureReal_preimage m.nullMeasurableSet] at h
  exact (pow_le_pow_left₀ (mul_nonneg hp.le measureReal_nonneg) h 2).trans
    (section_square m n s l lp)
end CS

end Exceptional
end
end CoulombR12
