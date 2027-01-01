import CoulombR12.RankUnits.Derivative

/-! Change of variables in all ten columns of the elastic differential. -/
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

def back (b : ℝ) (y : Input) : Input := (b^2 • y.1,b⁻¹ • y.2.1,b⁻¹ • y.2.2)
def forward (b : ℝ) (y : Input) : Input :=
  ((b^2)⁻¹ • y.1,b • y.2.1,b • y.2.2)

theorem response (h : Clock b T U) (e : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) (y : Input) :
    rel P (b^3*s) (b^3*t) (back b y) = phase b⁻¹ (rel Q s t y) := by
  simp only [rel,side_one,side_two,back,map_sub,launch_back h e hs ht]

theorem spatial_response (h : Clock b T U) (e : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) (y v : Input) :
    spatial P (b^3*s) (b^3*t) (back b y) v =
      b^2 • spatial Q s t y (forward b v) := by
  have f (x u z w : R3) : dPos P (b^3*s) (b^3*t) (b^2 • x,b⁻¹ • u) (z,w) =
      b^2 • dPos Q s t (x,u) ((b^2)⁻¹ • z,b • w) := by
    have k := dpos h e hs ht (x,u) (z,w)
    rw [phase_inverse h.pos,phase_apply] at k
    exact k
  change dPos P (b^3*s) (b^3*t) (b^2 • y.1,b⁻¹ • y.2.1) (v.1,v.2.1) -
      dPos P (b^3*s) (b^3*t) (b^2 • y.1,b⁻¹ • y.2.2) (v.1,v.2.2) =
    b^2 • (dPos Q s t (side true y) (side true (forward b v)) -
      dPos Q s t (side false y) (side false (forward b v)))
  rw [f,f,smul_sub]
  rfl

theorem linear_response (h : Clock b T U) (e : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) (y : Input) (w : Data) :
    linear P (b^3*s) (b^3*t) (back b y) w =
      b^2 • linear Q s t y (forward b w.1,(b^3)⁻¹*w.2) := by
  rw [linear,linear,column_apply,column_apply,spatial_response h e hs ht,
    response h e hs ht,phase_inverse h.pos,smul_add]
  simp only [smul_smul]
  have bp := h.pos
  congr 2
  field_simp

theorem preserves_rank (h : Clock b T U) (e : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) (y : Input) :
    rank (linear P (b^3*s) (b^3*t) (back b y)) ≤ rank (linear Q s t y) := by
  have bp := h.pos
  rw [← rank_smul (linear Q s t y) (by positivity : b^2 ≠ 0)]
  unfold rank
  apply Submodule.finrank_mono
  rintro _ ⟨w,rfl⟩
  exact ⟨(forward b w.1,(b^3)⁻¹*w.2),(linear_response h e hs ht y w).symm⟩

end
end CoulombR12.RankUnits
