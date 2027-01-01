import CoulombR12.CubeDetails.Bound
import CoulombR12.Returns.Elastic

/-! The exact outgoing threshold at lag d/2 and the union over both orderings with a single subpower loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CubeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

variable {ν : Measure PhasePoint}

theorem outgoing (h : returnCondition W P) (S : Threshold W ν) (hR : 0 < R) (hd : 0 < d)
    (hc : 0 < c) (hb : 1 ≤ b) :
    ∃ C : ℕ → ℝ, Subpower C ∧ ∀ (n : ℕ) (p : ℝ), 0 < p → Real.sqrt 3*p < 1 →
      (∫ q, adjacent (goodFlights W P (cutoff S c b n)) (allFlights P) R p q ∂away T R (d/2))
        ≤ C n * p^(11/8:ℝ) ∧
      (tests T R (d/2)).real (one W P (cutoff S c b n) p) ≤ 2*C n * p^(11/8:ℝ) := by
  obtain ⟨k,C,hk,_,v⟩ := estimate h hR (half_pos hd)
  have a := cutoff_cost S hc (zero_le_one.trans hb) (zero_le_one.trans hk)
  have u := (Subpower.const C).mul a
    (fun n => by have := cutoff_pos S hc b n; positivity)
  refine ⟨_,u,?_⟩
  intro n p hp hs
  have b₁ := v _ p (cutoff_pos S hc b n) hp hs
  refine ⟨b₁,?_⟩
  let F := allFlights P
  let G := goodFlights W P (cutoff S c b n)
  let M := away T R (d/2)
  have t := (comparison G F R M hp).trans b₁
  refine (measureReal_mono (one_sub W P (cutoff S c b n) p)).trans
    ((measureReal_union_le ..).trans ?_)
  change (M.prod (pairs R)).real (common F G p) +
    (M.prod (pairs R)).real (common G F p) ≤ 2*(C*(cutoff S c b n)⁻¹^k)*p^(11/8:ℝ)
  rw [swap F G R p M,two_mul,add_mul]
  exact add_le_add t t

end
end CoulombR12.CubeDetails
