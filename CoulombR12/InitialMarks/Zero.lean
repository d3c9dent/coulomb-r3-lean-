import CoulombR12.InitialMarks.Branch

/-! At the one-sided initial visit the two spatial radii exactly cancel both label powers and both velocity powers. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialMarks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial Passages.Marks
variable {n k : ℕ} {a T b C D N A R Q c L ψ η p : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {x z : PhasePoint} {K K' J : Set PhasePoint}
  {S : Threshold W (law F.extended)}
set_option synthInstance.maxSize 8192

theorem scale_at_zero (np : 0 < N) (qp : 0 < Q) (β ψ : ℝ) :
    N^2*Q^2*(Passages.radius N Q*N^(-β/2))^2*
      (Passages.radius N Q*N^ψ)^2 = N^(-β+2*ψ) := by
  change N^2*Q^2 * wide N (-β/2) Q ^ 2 * wide N ψ Q ^ 2 = _
  rw [wide_sq np qp,wide_sq np qp]
  have e : N^2*N^(-1+2*(-β/2))*N^(-1+2*ψ) = N^(-β+2*ψ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add np,← Real.rpow_add np]
    congr 1; push_cast;ring
  rw [←e]
  field_simp

theorem forecast_shell (np : 0 < N) (qp : 0 < Q) (R ψ η : ℝ) :
    N^2 * (N^η * (4*R*Q)^2 * wide N (-50*ψ) Q ^ 2 * wide N ψ Q ^ 2) =
      (4*R)^2 * N^(-(100*ψ)+2*ψ+η) := by
  rw [narrow_four np qp,mul_left_comm,← Real.rpow_natCast N 2,←Real.rpow_add np]
  congr 2
  push_cast
  ring

theorem slow (np : 1 < N) (g : fineMark ψ) {r v : ℝ}
    (rp : 0 < r) (vp : 0 ≤ v) (h : FreePin.q N r v ≤ Marks.cutoff N ψ)
    (f : 1 ≤ A*Real.log N) :
    let Q := FreePin.q N r v
    Q*((A*Real.log N)⁻¹*(N*r^2*Q^2)⁻¹) ≤ N*Q^3 ∧ N*Q^3 ≤ N^(3*(10*ψ)) := by
  let Q := FreePin.q N r v
  have hn := zero_lt_one.trans np
  have qp : 0 < Q := (Real.rpow_pos_of_pos hn _).trans_le (Start.floor_scale np.le rp vp)
  have e : Q = r + v + (Real.sqrt (N*r))⁻¹ :=
    min_eq_right ((min_lt_iff.mp (h.trans_lt (g.cut np))).resolve_left (lt_irrefl _)).le
  have b : (N*r)⁻¹ ≤ Q^2 := by
    have m : (Real.sqrt (N*r))⁻¹ ≤ Q := by rw [e]; linarith
    simpa only [inv_pow,Real.sq_sqrt (mul_pos hn rp).le] using
      pow_le_pow_left₀ (by positivity) m 2
  have a := pow_le_pow_left₀ (by positivity) b 2
  constructor
  · change Q*((A*Real.log N)⁻¹*(N*r^2*Q^2)⁻¹) ≤ N*Q^3
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ f)) qp.le).trans ?_
    field_simp at a ⊢
    nlinarith only [a]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ qp.le h 3) hn.le).trans (le_of_eq ?_)
  rw [Marks.cutoff,←Real.rpow_mul_natCast hn.le,mul_comm,←Real.rpow_add_one hn.ne']
  congr 1;push_cast;ring

end
end CoulombR12.InitialMarks
