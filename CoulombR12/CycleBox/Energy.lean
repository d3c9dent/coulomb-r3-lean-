import CoulombR12.CycleBox.Observations

/-! The time measure is left arbitrary until the two transitions have been chosen. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBox
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {p q r u s t d a T : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F G : PhasePoint → PhasePoint}

variable {Z : V → Motion} {p q : V → ℝ}

def observe (K : Set PhasePoint) (Z : V → Motion) (p q : V → ℝ) (f : V → V)
    (t : V → ℝ) (b : V) := smooth K (Z (f b) (t b)) (p b) (q b)

set_option maxHeartbeats 550000
lemma one (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion) (ρ : Measure (V → ℝ))
    (pp : ∀ b, 0 < p b) (qp : ∀ b, 0 < q b) :
    score c K Z p q ρ ≤ scale q *
      ∫⁻ t, ∫⁻ y, tests c volume (observe K Z p q id t) (observe K Z p q c.pred t) y
        ∂Measure.pi (fun _ => volume) ∂ρ := by
    have f : scale q ≠ ∞ := by unfold scale; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
    rw [←lintegral_const_mul' _ _ f]
    apply lintegral_mono
    intro t
    dsimp only
    rw [←lintegral_const_mul' _ _ f]
    exact lintegral_mono (reduce c K _ pp qp)

lemma observe_m (m : MeasurableSet K)
    (h : ∀ b, Measurable (uncurry (Z b))) (p q : V → ℝ) (f : V → V) (b : V) :
    Measurable (fun z : (V → ℝ) × PhasePoint × PhasePoint => observe K Z p q f z.1 b z.2) := by
  unfold observe
  exact meas (U:=Z (f b)) (p:=p b) (q:=q b) (f:=fun t : V → ℝ => t b)
    m (h (f b)) (measurable_pi_apply b)

lemma origin (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion) (p q : V → ℝ)
    (ρ : Measure (V → ℝ)) (b : V) :
    slice c K Z p q b ρ = ∫⁻ t, overlapCost volume volume
      (observe K Z p q id t b) (observe K Z p q c.pred t (c.after b)) ∂ρ := by
  unfold slice observe
  rw [c.before_after]
  rfl

theorem pair (c : Circuit V) (ne : j ≠ i) (m : MeasurableSet K)
    (h : ∀ b, Measurable (uncurry (Z b))) (ρ : Measure (V → ℝ))
    (mp : ∀ᵐ t ∂ρ, ∀ i b, MeasurePreserving (Z b (t i)) volume volume)
    (pp : ∀ b, 0 < p b) (qp : ∀ b, 0 < q b) :
    score c K Z p q ρ ^ 2 ≤ scale q ^ 2 * (slice c K Z p q i ρ * slice c K Z p q j ρ) := by
  refine (pow_le_pow_left' (one c K Z ρ pp qp) 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul' le_rfl
  rw [origin c K Z p q ρ i, origin c K Z p q ρ j]
  exact bound_two (μ:=volume) (ν:=volume) (ρ:=ρ) c ne
    (A:=observe K Z p q id) (B:=observe K Z p q c.pred)
    (mp.mono fun t e b => ⟨both m (e b b) (pp b) (qp b),both m (e b (c.pred b)) (pp b) (qp b)⟩)
    (observe_m m h p q id) (observe_m m h p q c.pred)

end
end CoulombR12.CycleBox
