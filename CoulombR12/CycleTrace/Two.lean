import CoulombR12.CycleTrace.Square

/-! Trace bound by two integrated Hilbert–Schmidt squares. Shared absolute times stay in the joint measure. -/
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

variable {T : Type} [MeasurableSpace T] {ρ : Measure T}
  {K : T → V → X × X → ℝ≥0∞} [Nonempty X]

def trace (c : Circuit V) (μ : Measure X) (ρ : Measure T) (K : T → V → X × X → ℝ≥0∞) :=
  ∫⁻ t, ∫⁻ z, part c (K t) Finset.univ z ∂Measure.pi (fun _ => μ) ∂ρ

theorem two (c : Circuit V) (ne : j ≠ i) (h : ∀ᵐ t ∂ρ, Contract μ (K t))
    (m : ∀ b, Measurable (fun a : T × X × X => K a.1 b a.2)) :
    trace c μ ρ K ^ 2 ≤
      (∫⁻ t, hs μ (K t i) ∂ρ) * (∫⁻ t, hs μ (K t j) ∂ρ) := by
  let f := fun b (z : T × (V → X)) => K z.1 b (z.2 b,z.2 (c.after b))
  have mf (b) : Measurable (f b) := (m b).comp (measurable_fst.prodMk
    (((measurable_pi_apply b).comp measurable_snd).prodMk
      ((measurable_pi_apply (c.after b)).comp measurable_snd)))
  let w := fun z => ∏ b ∈ rest i j, f b z
  have mw : Measurable w := Finset.measurable_prod _ fun b _ => mf b
  let ν : Measure (T × (V → X)) := ρ.prod (Measure.pi fun _ => μ)
  have a := schwarz (μ:=ν) (mf i) (mf j) mw
  have e : trace c μ ρ K = ∫⁻ z, w z * (f i z * f j z) ∂ν := by
    unfold ν
    rw [lintegral_prod (fun z => w z * (f i z * f j z)) (mw.mul ((mf i).mul (mf j))).aemeasurable]
    apply lintegral_congr
    intro t
    apply lintegral_congr
    intro y
    change (∏ b, f b (t,y)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩)]
    unfold w rest
    ac_rfl
  rw [e]
  apply a.trans
  apply mul_le_mul'
  · unfold ν
    rw [lintegral_prod (fun z => w z * (f i z)^2) (mw.mul ((mf i).pow_const _)).aemeasurable]
    exact lintegral_mono_ae (h.mono fun t ht => ht.square c ne)
  unfold ν
  rw [lintegral_prod (fun z => w z * (f j z)^2) (mw.mul ((mf j).pow_const _)).aemeasurable]
  refine lintegral_mono_ae (h.mono fun t ht => ?_)
  have d := ht.square c ne.symm
  rw [show rest j i = rest i j from Finset.erase_right_comm] at d
  exact d

end
end CoulombR12.CycleTrace
