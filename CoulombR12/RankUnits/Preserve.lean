import CoulombR12.RankUnits.Response

/-! The original support and elastic rank hypotheses imply exactly their rescaled versions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RankUnits
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting Returns
open Exceptional (dPos)
variable {R p α : ℝ} {K : Set PhasePoint}
open CoulombR3.Section4.Units (Clock phase scaled cancel undo phase_inverse phase_apply density)
open ElasticRank (ConditionT rel linear spatial side side_one side_two Input Data)
open CoulombR12.Units (move_conjugate launch_back scaled_scattering)
variable {U : ℝ} {Q : Density U} {h : Clock b T U} {u u' : R3}
set_option maxHeartbeats 540000
attribute [local irreducible] rank RankTest.matrix
open RankTest (rank_smul matrix_eq matrix_self)

lemma support_back (_h : Clock b T U) (e : Q.f = scaled b P.f) (s : ℝ) :
    MapsTo (phase b⁻¹) (tsupport (Q.f s)) (tsupport (P.f (b^3*s))) := by
  have k : MapsTo (phase b⁻¹) (support (Q.f s)) (support (P.f (b^3*s))) := by
    intro z hz
    change Q.f s z ≠ 0 at hz
    rw [e,scaled,CoulombR3.Section4.Units.density] at hz
    exact right_ne_zero_of_mul hz
  exact k.closure (phase b⁻¹).continuous

theorem preserves_S (h : Clock b T U) (e : Q.f = scaled b P.f)
    (m : RankTest.S P) : RankTest.S Q := by
  intro s hs t ht i z hz
  have g := m _ (h.mem hs) _ (h.mem ht) (mul_lt_mul_of_pos_left i h.factor)
    (phase b⁻¹ z) (support_back h e s hz)
  rwa [block h e hs ht,rank_smul _ h.factor.ne'] at g

theorem preserves_T (h : Clock b T U) (e : Q.f = scaled b P.f)
    (m : ConditionT P) : ConditionT Q := by
  intro s hs t ht i x v w u u' k l f ne z
  have a := support_back h e s k
  have c := support_back h e s l
  rw [phase_inverse h.pos] at a c
  have r : b⁻¹ • u ≠ b⁻¹ • u' := by
    intro g
    have q := congrArg (fun x : R3 => b • x) g
    simp only [smul_inv_smul₀ h.pos.ne'] at q
    exact ne q
  have y := response h e hs ht (x,u,u')
  rw [phase_inverse h.pos,z,smul_zero] at y
  have p := m _ (h.mem hs) _ (h.mem ht) (mul_lt_mul_of_pos_left i h.factor) (b^2 • x)
    (b⁻¹ • v) (b⁻¹ • w) (b⁻¹ • u) (b⁻¹ • u') a c (scaled_scattering f _) r
    (congrArg Prod.fst y)
  exact p.trans (preserves_rank h e hs ht (x,u,u'))

end
end CoulombR12.RankUnits
