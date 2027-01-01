import CoulombR12.Statement.Flow

/-! Equivalence of the manuscript assumptions and the internal estimates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Statement
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Background Picard Returns
open scoped Interval RealInnerProductSpace
variable {T R d k r : ℝ}

/-- Inverse moments, with the integrand valued in the extended
nonnegative reals. In particular 0^(-A) = ∞ for A > 0. -/
def M (f₀ θ : PhasePoint → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A →
    (∫⁻ z, ENNReal.ofReal (f₀ z) * (ENNReal.ofReal (θ z)) ^ (-A)) < ⊤

/-- Velocity changes are quantified on the entire bounded region,
regardless of whether the four phases are occupied. -/
def E (T : ℝ) (Ψ : Flow) (θ Γ : PhasePoint → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ c b : ℝ, 0 < c ∧ 1 ≤ b ∧
    ∀ s ∈ Icc 0 T, ∀ x v w u u' : R3, ‖x‖ ≤ R → ‖v‖ ≤ R → ‖w‖ ≤ R →
      ‖u‖ ≤ R → ‖u'‖ ≤ R → v+w = u+u' → ‖v-w‖ = ‖u-u'‖ →
      c * (min (θ (Ψ s 0 (x,v))) (θ (Ψ s 0 (x,w)))) ^ b ≤
        max (Γ (Ψ s 0 (x,u))) (Γ (Ψ s 0 (x,u')))

/-- The exponent of the weights may depend on R, d and η, never on r. -/
def W (T : ℝ) (Ψ : Flow) (Γ : PhasePoint → ℝ) : Prop :=
  ∀ R d η : ℝ, 0 < R → 0 < d → 0 < η →
    ∃ k C : ℝ, 1 ≤ k ∧ ∀ r : ℝ, 0 < r → r < 1 →
      integralW T Ψ Γ R d k r ≤ C * r ^ (3-η)

variable (Q : Tower.First T) (P : Density T) (e : P.f = Q.f) (w : Weights)
include e

theorem elastic_iff : elasticCondition w P ↔ E T (phase Q) w.θ w.Γ := by
  have a (s : ℝ) (hs : s ∈ Icc 0 T) :=
    phase_eq Q P e hs (left_mem_Icc.mpr (hs.1.trans hs.2))
  constructor
  · intro h R hp
    obtain ⟨c,b,cp,bp,H⟩ := h R hp
    refine ⟨c,b,cp,bp,?_⟩
    intro s hs x v y u u' hx hv hy hu hu' p q
    rw [a s hs]
    exact H s hs x v y u u' hx hv hy hu hu' ⟨p,q⟩
  intro h R hp
  obtain ⟨c,b,cp,bp,H⟩ := h R hp
  refine ⟨c,b,cp,bp,?_⟩
  intro s hs x v y u u' hx hv hy hu hu' b
  have l := H s hs x v y u u' hx hv hy hu hu' b.1 b.2
  rw [a s hs] at l
  exact l

theorem return_iff : returnCondition w P ↔ W T (phase Q) w.Γ := by
  constructor
  · intro h R d η rp dp ep
    obtain ⟨k,C,hk,_,H⟩ := h R d η rp dp ep
    refine ⟨k,C,hk,?_⟩
    intro r hr hr'
    rw [integral_eq Q P e,← weighted_eq P w (zero_le_one.trans hk)]
    exact H r hr hr'
  intro h R d η rp dp ep
  obtain ⟨k,C,hk,H⟩ := h R d η rp dp ep
  refine ⟨k,max C 0,hk,le_max_right ..,?_⟩
  intro r hr hr'
  rw [weighted_eq P w (zero_le_one.trans hk),← integral_eq Q P e]
  exact (H r hr hr').trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hr.le _))

end
end CoulombR12.Statement
