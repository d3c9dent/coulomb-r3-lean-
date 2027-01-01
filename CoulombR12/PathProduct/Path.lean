import CoulombR12.PathProduct.Bound

/-! Lemma l:path on a product of k independent phases, so d=k+1 edges. For k at least two, the second conclusion needs no Lipschitz endpoint hypothesis. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PathProduct
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
open scoped Interval
open ProbabilityTheory
variable {B : IntervalBackground} {C p q p' q' s t b D L R lam : ℝ}
  {X V Z U V' U' : ℝ → R3} {J : Set ℝ} {z : PhasePoint}
  {skip left right : Bool} {k n : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
open ContactRules
variable {α : Type} {F : PhasePoint → α} {A Z₀ : α} {u : Fin k → PhasePoint}

theorem lemma_path (B : IntervalBackground) (C L R : ℝ) (ln : 0 ≤ L) (rn : 0 ≤ R)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-B.Tbar) B.T → B.Short J →
    ∀ b : ℝ, 0 < b → b ≤ 1 →
    ∀ X V Z U : ℝ → R3, Measurable X → Measurable V → Measurable Z → Measurable U →
    (∀ t ∈ J, ‖X t‖ ≤ R) → (∀ t ∈ J, ‖Z t‖ ≤ R) →
    ∀ p q : Fin (k+1) → ℝ, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, q i ≤ 1) →
    (∀ i, b ≤ p i*q i) → ∀ w : Fin (k+1) → Bool,
    let E := ∫⁻ x, product B J C X V Z U p q w x
      ∂Measure.pi (fun _ : Fin k => phaseDensity (B.f 0))
    ((∀ t ∈ J, ∀ s ∈ J, ‖Z s-Z t‖ ≤ L*|t-s|) →
      E ≤ ENNReal.ofReal D * ⨆ (r : ℝ) (_ : r ∈ Icc b 1), BTest J b r X Z) ∧
    (2 ≤ k → E ≤ ENNReal.ofReal (D/b)) := by
  let A := B.C_path (enlarge B C) L R k
  let D := max 1 (max A (2*A))
  have l : A ≤ D := (le_max_left ..).trans (le_max_right ..)
  have h : 2*A ≤ D := (le_max_right ..).trans (le_max_right ..)
  refine ⟨D,lt_max_of_lt_left zero_lt_one,?_⟩
  intro J m d j b bp bu X V Z U hx hv hz hu x z p q pp qp qu scale w E
  have a := bound (C:=C) m d hx hv hz hu p q w pp qp
  have v := centre_meas (w 0) (q 0) hv
  have u := centre_meas (w (Fin.last k)) (q (Fin.last k)) hu
  constructor
  · intro lip
    exact (a.trans (B.lemma_2_3_path m d j (ContactRules.positive B C) bp bu ln rn
      hx v hz u lip x z hk pp qp qu scale)).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal l) zero_le)
  · intro two
    have last : B.pathExpectation J (enlarge B C) X (centre (w 0) (q 0) V)
        Z (centre (w (Fin.last k)) (q (Fin.last k)) U) k p q ≤ ENNReal.ofReal (2*A/b) := by
      obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
      exact B.lemma_2_3_path_ge_three m d j (ContactRules.positive B C) bp bu ln rn
        hx v hz u x z pp qp qu scale
    exact (a.trans last).trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h bp.le))

end
end CoulombR12.PathProduct
