import CoulombR12.LimitDetails.Kinetic
import CoulombR12.LimitDetails.Potential

/-! The four literal energies, with the unordered potential sum, and a single Lᵖ bound for all positive sample sizes and 1 ≤ p < 3. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LimitDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Quadratic (assign confined assign_l2)
open CoulombR3.Section4.Averages (copies sample_ae expected_cell deviation_int cut)
open CoulombR3.Section4.Matching (dyadic scale deviation)
open scoped RealInnerProductSpace Interval
variable {n j : ℕ} {a T R C p : ℝ} {G : FlowData a T} {B : IntervalBackground}
    {ρ : Measure PhasePoint}
set_option linter.unusedSectionVars false

open Energy
open CoulombR3.Section4.Energy (ke kin pot initial Second)
variable {t : ℝ} {x : State n}

open CoulombR3.Section4.Energy (lp_integral initial_m initial_one kinetic_formula potential_formula)
open CoulombR3.Section4.Rates (Pair)

theorem definitions (x : State n) (ht : t ∈ Icc 0 B.T) :
    kin x = (∑ i, ‖(x i).2‖^2)/(2*n) ∧
    pot x = (∑ q : Pair n, ‖(x q.val.1).1-(x q.val.2).1‖⁻¹)/(n:ℝ)^2 ∧
    kinF B t = (1/2:ℝ)*(∫ z : PhasePoint, ‖z.2‖^2*B.f t z) ∧
    potF B t = (1/2:ℝ)*∫ q : R3 × R3, density B t q.1*density B t q.2/‖q.1-q.2‖ :=
  ⟨kinetic_formula _,potential_formula _,kinetic_continuum ht,potential_continuum ht⟩

theorem moment (B : IntervalBackground) (p₁ : 1 ≤ p) (p₃ : p < 3) (n : ℕ) [NeZero n] :
    eLpNorm (fun x => 1+kin x+pot x) (ENNReal.ofReal p) (samples B (Fin n)) ≤
      ENNReal.ofReal ((initialCap B p)^(1/p)) := by
  have pp := zero_lt_one.trans_le p₁
  have eq : (fun x : State n => 1+kin x+pot x) = initial := by
    funext x
    rw [add_assoc]
    rfl
  have a (x : State n) : ‖initial x‖ = initial x :=
    Real.norm_of_nonneg (zero_le_one.trans (initial_one x))
  have ⟨i,c⟩ := initial_moment B p₁ p₃ n
  have m : Integrable (fun x => ‖initial x‖ ^ p) (samples B (Fin n)) := by
    simp_rw [a];exact i
  rw [eq,lp_integral (initial_m n).aemeasurable pp m]
  simp_rw [a]
  have l : 0 ≤ ∫ x, initial x ^ p ∂samples B (Fin n) :=
    integral_nonneg fun _ => Real.rpow_nonneg (zero_le_one.trans (initial_one _)) _
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow l c (by positivity))

theorem uniform (B : IntervalBackground) (p₁ : 1 ≤ p) (p₃ : p < 3) :
    (⨆ n : ℕ, ⨆ _ : 0 < n, eLpNorm (fun x => 1+kin x+pot x)
      (ENNReal.ofReal p) (samples B (Fin n))) < ∞ := by
  refine lt_of_le_of_lt (b:=ENNReal.ofReal ((initialCap B p)^(1/p))) ?_ ENNReal.ofReal_lt_top
  refine iSup_le fun n => iSup_le fun q => ?_
  let : NeZero n := ⟨q.ne'⟩
  exact moment B p₁ p₃ n

end
end CoulombR12.LimitDetails
