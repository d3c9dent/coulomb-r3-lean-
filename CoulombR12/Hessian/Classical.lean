import CoulombR12.Hessian.Joint
import CoulombR12.Classical.Upgrade

/-! Classical existence, uniqueness, two spatial field derivatives and continuation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Hessian
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace
variable {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R C T s t r δ : ℝ} {x y : R3} {g : ℝ → PhasePoint → G}
  {P : Density T}

/-- All differentiability and boundedness assertions in (p:classical) use
the actual convolution field on the prescribed closed time interval. -/
structure Bounds (P : Density T) : Prop where
  value : ContinuousOn (uncurry (selfField P.f)) (Icc 0 T ×ˢ univ)
  first : ContinuousOn (uncurry P.J) (Icc 0 T ×ˢ univ)
  second : ContinuousOn (uncurry P.Hess) (Icc 0 T ×ˢ univ)
  derivative : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (selfField P.f t) (P.J t x) x
  derivative₂ : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (P.J t) (P.Hess t x) x
  symmetric : ∀ t ∈ Icc 0 T, ∀ x u v, ⟪P.J t x u,v⟫ = ⟪u,P.J t x v⟫
  uniform : ∀ t ∈ Icc 0 T, ∀ x,
    ‖selfField P.f t x‖ ≤ P.M ∧ ‖P.J t x‖ ≤ P.M ∧ ‖P.Hess t x‖ ≤ P.M

lemma bounds (P : Density T) : Bounds P :=
  ⟨P.ce,P.cj,P.hessian_continuous,P.de,P.dj,P.sym,
    fun t ht x => ⟨P.be t ht x,P.bj t ht x,P.bh t ht x⟩⟩

open scoped Interval
/-- Existence, uniqueness in the comparison class and the continuation
criterion. A cofinal family of intervals suffices in the last assertion. -/
theorem proposition_classical (I : C11.Datum) :
    (∃ T : ℝ, 0 < T ∧ ∃ P : Density T, P.f 0 = I.p ∧ Bounds P ∧
      ∀ Q : Tower.First T, Q.f 0 = I.p → ∀ t ∈ Icc 0 T, P.f t = Q.f t) ∧
    (∀ U S A : ℝ, (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ T < U ∧ U-ε < T ∧
      ∃ P : Density T, P.f 0 = I.p ∧
        (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) ∧ (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A) →
      ∃ V : ℝ, U < V ∧ ∃ Q : Density V, Q.f 0 = I.p ∧ Bounds Q ∧
        ∀ {T : ℝ} (P : Density T), T ≤ U → P.f 0 = I.p →
          ∀ t ∈ Icc 0 T, Q.f t = P.f t) := by
  obtain ⟨T,tp,P,e⟩ := I.exists_local
  refine ⟨⟨T,tp,P,e,bounds P,fun Q h => C11.compare_first P Q (e.trans h.symm)⟩,?_⟩
  intro U S A h
  obtain ⟨V,v,Q,q,u⟩ := C11.continuation I.compact I.regular h
  exact ⟨V,v,Q,q,bounds Q,u⟩

end
end CoulombR12.Hessian
