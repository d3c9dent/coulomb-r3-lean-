import CoulombR12.CycleTrace.Turn

/-! Cycle inequality on an arbitrary time domain, including correlated sampling times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag TreeVolume
set_option linter.unusedSectionVars false
variable {V X : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {s : Finset V} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
  {A B : Y × X → ℝ≥0∞}

variable {T : Type} [MeasurableSpace T] {ρ : Measure T} [Nonempty X]

def overlapCost (ν : Measure Y) (μ : Measure X) (A B : Y × X → ℝ≥0∞) :=
  ∫⁻ y, gram μ A A y * gram μ B B y ∂ν.prod ν

theorem bound_two (c : Circuit V) (ne : j ≠ i)
    {A B : T → V → Y × X → ℝ≥0∞}
    (h : ∀ᵐ t ∂ρ, ∀ b, Both ν μ (A t b) ∧ Both ν μ (B t b))
    (m : ∀ b, Measurable (fun z : T × Y × X => A z.1 b z.2))
    (n : ∀ b, Measurable (fun z : T × Y × X => B z.1 b z.2)) :
    (∫⁻ t, ∫⁻ y, tests c μ (A t) (B t) y ∂Measure.pi (fun _ => ν) ∂ρ)^2 ≤
      (∫⁻ t, overlapCost ν μ (A t i) (B t (c.after i)) ∂ρ) *
      (∫⁻ t, overlapCost ν μ (A t j) (B t (c.after j)) ∂ρ) := by
  let K := fun t => crossing c ν (A t) (B t)
  have ma (t b) : Measurable (A t b) := (m b).comp (measurable_const.prodMk measurable_id)
  have ma' (t b) : Measurable (B t b) := (n b).comp (measurable_const.prodMk measurable_id)
  have mb (b) : Measurable (fun z : T × X × Y => adjoint (A z.1 b) z.2) :=
    (m b).comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have mb' (b) : Measurable (fun z : T × X × Y => adjoint (B z.1 b) z.2) :=
    (n b).comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have e (t b) : overlapCost ν μ (A t b) (B t (c.after b)) = hs μ (K t b) :=
    (overlap ν μ (ma t b) (ma' t _)).symm
  simp_rw [e,turn c ν μ (ma _) (ma' _)]
  exact two c ne (K:=K) (h.mono fun _ t => turns c (fun b => (t b).1) (fun b => (t b).2))
    (fun b => gram_joint ν (A:=fun t => adjoint (A t b))
      (B:=fun t => adjoint (B t (c.after b))) (mb _) (mb' _))

end
end CoulombR12.CycleTrace
