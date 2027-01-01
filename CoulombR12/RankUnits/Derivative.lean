import CoulombR12.ElasticRank.Volume
import CoulombR12.Units.Weights

/-! The full phase tangent and the normalized shooting matrix under a change of units. -/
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
open ElasticRank (ConditionT rel linear spatial side Input Data)
open CoulombR12.Units (move_conjugate launch_back scaled_scattering)
variable {U : ℝ} {Q : Density U} {h : Clock b T U} {u u' : R3}
set_option maxHeartbeats 540000
attribute [local irreducible] rank RankTest.matrix
open RankTest (rank_smul matrix_eq matrix_self)

lemma move_back (h : Clock b T U) (e : Q.f = scaled b P.f) (hs : s ∈ Icc 0 U)
    (ht : t ∈ Icc 0 U) (z : PhasePoint) :
    phase b⁻¹ (Q.move s t z) = P.move (b^3*s) (b^3*t) (phase b⁻¹ z) := by
  have j := move_conjugate h e hs ht (phase b⁻¹ z)
  rw [undo h.pos] at j
  rw [j,cancel h.pos]

lemma derivative (h : Clock b T U) (e : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) (z y : PhasePoint) :
    dFlow P (b^3*s) (b^3*t) (phase b⁻¹ z) y =
      phase b⁻¹ (dFlow Q s t z (phase b y)) := by
  have l := (dFlow_deriv P (h.mem hs) (h.mem ht) (phase b⁻¹ z)).comp z
    (phase b⁻¹).hasFDerivAt
  have r := (phase b⁻¹).hasFDerivAt.comp z (dFlow_deriv Q hs ht z)
  have eq : phase b⁻¹ ∘ Q.move s t = P.move (b^3*s) (b^3*t) ∘ phase b⁻¹ :=
    funext (move_back h e hs ht)
  rw [eq] at r
  have i := DFunLike.congr_fun (l.unique r) (phase b y)
  change dFlow P (b^3*s) (b^3*t) (phase b⁻¹ z) (phase b⁻¹ (phase b y)) = _ at i
  rwa [cancel h.pos] at i

lemma dpos (h : Clock b T U) (e : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) (z y : PhasePoint) :
    dPos P (b^3*s) (b^3*t) (phase b⁻¹ z) y =
      b^2 • dPos Q s t z (phase b y) := by
  have i := derivative h e hs ht z y
  rw [phase_inverse h.pos (dFlow Q s t z (phase b y))] at i
  exact congrArg Prod.fst i

theorem block (h : Clock b T U) (e : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) (z : PhasePoint) :
    blockB P (b^3*s) (b^3*t) (phase b⁻¹ z) = b^3 • blockB Q s t z := by
  apply ContinuousLinearMap.ext
  intro w
  change dPos P (b^3*s) (b^3*t) (phase b⁻¹ z) (0,w) = b^3 • dPos Q s t z (0,w)
  rw [dpos h e hs ht,show phase b (0,w) = b • ((0,w):PhasePoint) by
    simp [phase_apply,Prod.smul_mk],map_smul,smul_smul]
  rw [show b^2*b = b^3 by ring]

theorem normalized (h : Clock b T U) (e : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) (z : PhasePoint) :
    RankTest.matrix P (b^3*s) (b^3*t) (phase b⁻¹ z) = RankTest.matrix Q s t z := by
  by_cases k : t = s
  · subst t
    rw [matrix_self P (h.mem hs),matrix_self Q hs]
  have c := h.factor
  have l : b^3*t ≠ b^3*s := (mul_right_injective₀ c.ne').ne k
  rw [matrix_eq P (h.mem hs) (h.mem ht) l,matrix_eq Q hs ht k,block h e hs ht,
    ← mul_sub,smul_smul, mul_inv_rev, mul_assoc,inv_mul_cancel₀ c.ne',mul_one]

end
end CoulombR12.RankUnits
