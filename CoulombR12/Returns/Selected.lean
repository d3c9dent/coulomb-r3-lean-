import CoulombR12.Returns.Elastic

/-! Separate earlier encounters on the incoming branch from later elastic returns. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Returns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {T R d p c b k α : ℝ} {P : Density T} {W : Weights} {μ : Measure PhasePoint}

/-- Earlier encounters use the actual incoming branch. Only for later
encounters can the switch of relative velocity send both particles outside
the good set. The same first time and the same gap are required here. -/
def selected (P : Density T) (S : Threshold W μ) (R d p : ℝ) (n : ℕ) :=
  admitted P S R d p n ∩ {z |
    0 < W.θ (pre P z.1 z.2.1) ∨ ∃ t ∈ Icc 0 T,
      d ≤ t-z.1.1 ∧ observe z t ∈ hit P p}

/-- Common analytic inputs of the two proofs. In the weighted theorem all
three fields follow from (M), (E), (W). The geometric criterion uses (S), (T)
directly to prove the last field. -/
structure Admissible (W : Weights) (P : Density T) : Prop where
  mass : massCondition W (phaseDensity (P.f 0))
  returns : returnCondition W P
  volume : ∀ {μ : Measure PhasePoint} (S : Threshold W μ), 0 ≤ T →
    ∀ {R d α : ℝ}, 0 < R → 0 < d → 0 < α →
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ (n:ℝ)^(-α) →
      (seeds T R).real (selected P S R d p n) ≤ p^(1/3:ℝ)

theorem Hypotheses.admissible (h : Hypotheses W P) : Admissible W P := by
  refine ⟨h.mass,h.returns,?_⟩
  intro μ S ht R d α hr hd hp
  filter_upwards [elastic_volume h S ht hr hd hp] with n i p k l
  exact le_trans (measureReal_mono inter_subset_left) (i p k l)

end
end CoulombR12.Returns
