import CoulombR12.RateDetails.Weights
import CoulombR12.OriginalLabels.Force

/-! The original acceleration residual and the per-label bound with the sum over strong neighbours restored. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RateDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Sync CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section3.FirstEquality
open CoulombR12.Rates CoulombR12.Strong
open Passages.Graph
open CoulombR3.Section4.Rates (Pair edgeConst singleton_mass twice_pairs)
variable {n k : ℕ} {D Z ε η γ d c C τ : ℝ} {B : IntervalBackground} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {u : Passages.Graph.Settings} {Λ : Finset ℝ}
set_option linter.unusedSectionVars false

open CoulombR3.Section2.Background.Picard
/-- The squared supremum in the paper is taken over the integrated
acceleration error, without absolute values inside the time integral. -/
def Dsq (B : IntervalBackground) (y : State n) (i : Fin n) :=
  bulkSupOn (fun t => ‖∫ u in (0:ℝ)..t, (deriv (fun v => (run y v i).2) u -
      B.E u (run y u i).1)‖^2) B.T

lemma rate_square (np : 0 < (n:ℝ)) (γ : ℝ) :
    Restoration.R (2*γ) n ^ 2 = (n:ℝ)^(-1+4*γ) := by
  rw [Restoration.R,← Real.rpow_mul_natCast np.le]
  congr 1
  push_cast
  ring

theorem primitive (np : 0 < (n:ℝ)) (h : IsOrbit B y B.T P)
    (v : Rows r B u.A C y P) (i : Fin n) :
    Dsq B y i ≤ error B y i ^ 2 ∧
    error B y i ^ 2 ≤ sqCost B * ((n:ℝ)^(-1+4*r.γ) +
      traceFee r B u.A * (Real.log n / n) * ∑ j ∈ Finset.univ.erase i,
        bulkWeight P B.T u.A i j) := by
  have safe : y ∈ safe 0 := h.input ▸ h.physical.initial
  refine ⟨csSup_le ((nonempty_Icc.mpr B.hT.le).image _) ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    dsimp only
    rw [← residual_eq_integral np safe B i ht.1]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact le_trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))) (v.sup i t ht)
  simpa only [rate_square np,row] using v.sq i

/-- The same left-hand side written for the two-sided particle solution
and the original density of the theorem. -/
theorem original {T a : ℝ} {G : FlowData a T} {Q : Tower.First T}
    (e : G.f = Q.f) (np : 0 < n) (hy : y ∈ safe 0) (i : Fin n) :
    bulkSupOn (fun t => ‖OriginalLabels.primitive Q y i t‖^2) T =
      Dsq G.extended y i := by
  apply congrArg sSup
  apply Set.image_congr
  intro t ht
  have q : 0 ≤ t := ht.1
  rw [OriginalLabels.primitive_eq e np hy i ht,
    residual_eq_integral (by exact_mod_cast np) hy G.extended i q]

end
end CoulombR12.RateDetails
