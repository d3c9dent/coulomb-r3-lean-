import CoulombR12.IntervalChange.Prefix

/-! Exact scaling of the spatial infimum, action and directional Rayleigh quotient. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalChange
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Critical (dilate)
open Directional
open CoulombR3.Section4.Units (Clock scaled phase scaled_cancel)
open Escape (Margin)
open Exceptional (blockB)
open RankTest (matrix)
variable {Q : Density S} {u : ℝ → R3}
attribute [local irreducible] Density.J
set_option synthInstance.maxSize 8192

theorem gradient (h : Clock b T S) (e : Q.f = scaled b P.f)
    (ht : t ∈ Icc 0 S) (x : R3) :
    Q.J t x = b^6 • P.J (b^3*t) (b^2 • x) :=
  (Q.de _ ht x).unique (by rw [e];exact Units.gradient_phase P h.pos (h.mem ht) x)

lemma form_eq (h : Clock b T S) (e : Q.f = scaled b P.f)
    (ht : t ∈ Icc 0 S) (x w : R3) :
    form (Q.J t x) w = b^6*form (P.J (b^3*t) (b^2 • x)) w := by
  rw [gradient h e ht,form,form,← real_inner_smul_right]
  rfl

theorem directional (h : Clock b T S) (e : Q.f = scaled b P.f)
    (ht : t ∈ Icc 0 S) (w : R3) :
    m Q t w = b^6*m P (b^3*t) w := by
  have p := h.pos
  apply le_antisymm
  · rw [← div_le_iff₀' (by positivity)]
    apply le_ciInf
    intro x
    rw [div_le_iff₀' (by positivity)]
    apply (at_pos Q ht w ((b^2)⁻¹ • x)).trans_eq
    rw [form_eq h e ht,smul_inv_smul₀ (by positivity)]
  apply le_ciInf
  intro x
  rw [form_eq h e ht]
  exact mul_le_mul_of_nonneg_left (at_pos P (h.mem ht) _ _) (by positivity)

theorem energy (h : Clock b T S) (e : Q.f = scaled b P.f)
    (r : Trial u T) :
    action Q (dilate (b^3) u) S = b^3*action P u T := by
  have g := Critical.map r h.factor h.finish
  have k : ∫ t in (0:ℝ)..S, m Q t (path (dilate (b^3) u) t) =
      ∫ t in (0:ℝ)..S, b^6*m P (b^3*t) (path u (b^3*t)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.stop.le]
    intro t ht
    dsimp only
    rw [directional h e ht,Critical.primitive]
  rw [action_eq g.toSquare Q h.stop.le le_rfl,action_eq r.toSquare P h.start.le le_rfl,
    Critical.cost u h.factor h.finish,k,intervalIntegral.integral_const_mul,
    ← h.integral (fun t => m P t (path u t)),smul_eq_mul]
  ring

lemma subset (h : Clock b T S) (e : Q.f = scaled b P.f) :
    quotients P T ⊆ quotients Q S := by
  rintro _ ⟨u,k,j,rfl⟩
  refine ⟨_,Critical.map k h.factor h.finish,?_,?_⟩
  · rw [Critical.cost u h.factor h.finish]; exact mul_pos h.factor j
  rw [Critical.cost u h.factor h.finish,energy h e k,mul_div_mul_left _ _ h.factor.ne']

theorem quotient (h : Clock b T S) (e : Q.f = scaled b P.f) :
    constant Q S = constant P T := by
  unfold constant
  rw [Subset.antisymm (subset h.inverse (show P.f = scaled b⁻¹ Q.f by
    rw [e,scaled_cancel h.pos])) (subset h e)]

end
end CoulombR12.IntervalChange
