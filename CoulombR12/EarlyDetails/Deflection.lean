import CoulombR12.EarlyDetails.Threshold
import CoulombR12.EarlyDetails.Mass

/-! Both logarithmic comparisons for the actual impulse parameter, the weak regime and the final power after integrating time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.EarlyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Scattering (halfCore)
open MarkDetails (logFee)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R J ψ Ω ν : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

theorem sharp (z : Dates.Ready cal A w.p Λ d M P) (tag : Marks.marked F.base A.ψ e)
    (hit : P.N^(100*A.ψ) ≤ e.initialScale * Marks.weight e T A.Tbar A.A)
    (m : Match cal f) :
    let estimate := Real.sqrt (P.N^(100*A.ψ) / effective P.N f.Q)
    estimate ≤ Real.sqrt (upperFee cal A P.N) * pulseTheta P.N f.p f.Q ∧
    pulseTheta P.N f.p f.Q ≤ Real.sqrt (logFee cal A P.N) * estimate := by
  obtain ⟨_,hi,lo⟩ := self z tag hit
  rw [←JumpTest.height m] at hi lo
  have l : 0 ≤ upperFee cal A P.N :=
    (pos_of_mul_pos_left ((Real.rpow_pos_of_pos P.hN _).trans_le lo) f.Dscale_pos.le).le
  have r : 0 ≤ logFee cal A P.N :=
    (pos_of_mul_pos_left (f.Dscale_pos.trans_le hi) (Real.rpow_nonneg P.hN.le _)).le
  have np : 0 ≤ effective P.N f.Q := by unfold effective;positivity [P.hN,f.hQ]
  dsimp only
  rw [f.relations.2.2,←Real.sqrt_mul l,←Real.sqrt_mul r,←mul_div_assoc,←mul_div_assoc]
  exact ⟨Real.sqrt_le_sqrt (div_le_div_of_nonneg_right lo np),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hi np)⟩

theorem weak (z : Dates.Ready cal A w.p Λ d M P) (tag : Marks.marked F.base A.ψ e)
    (hit : P.N^(100*A.ψ) ≤ e.initialScale * Marks.weight e T A.Tbar A.A)
    (m : Match cal f) (cut : P.N^(9*(100*A.ψ)/8) ≤ effective P.N f.Q) :
    pulseTheta P.N f.p f.Q ≤ Real.sqrt (logFee cal A P.N) * P.N^(-(100*A.ψ)/16) :=
  (sharp z tag hit m).2.trans
    (mul_le_mul_of_nonneg_left (deflection P.hN f.hQ cut) (Real.sqrt_nonneg _))

theorem identity (np : 0 < N) (qp : 0 < Q) :
    Q*N^(-β-b) * radius N Q ^ 2 * N^(2*ψ) = N^(-1-β-b+2*ψ:ℝ) := by
  rw [radius_sq np qp,show -1-β-b+2*ψ = -1+(-β-b)+2*ψ by ring,
    Real.rpow_add np,Real.rpow_add np,Real.rpow_neg np.le,Real.rpow_one]
  field_simp

end
end CoulombR12.EarlyDetails
