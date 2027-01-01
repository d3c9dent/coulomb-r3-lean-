import CoulombR12.RateDetails.Mean

/-! The three trajectory inequalities on the same stopping event for all sufficiently large samples. -/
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

/-- No further event is needed after the common stopping test. The
constant, decay threshold, and analytic majorant are uniform in the sample. -/
theorem final_estimate (B : IntervalBackground) (r : Coordinates.Range)
    (u : Settings) (dp : 0 < D) (delta : r.δ' ≤ r.p.deltaStar)
    (hd : r.δ < ε) (hg : 4*r.γ < ε) (Z : ℝ) :
    (endRate B r u D =o[atTop] fun N : ℝ => N^(-1+ε)) ∧
    ∀ᶠ n : ℕ in atTop, Terminal r D Z n →
      ∀ {Λ : Finset ℝ} {y : State n}, complete B r u D Z Λ y →
        ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
          IsOrbit B y B.T P ∧
          pairs P B u ≤ markedSum P B u hn hc ∧
          markedSum P B u hn hc ≤ enlarged P B u D Z hn hc ∧
          enlarged P B u D Z hn hc ≤ 2*Real.exp (1/D^2)*(n:ℝ)^(1+r.δ) ∧
          (∀ i : Fin n, Dsq B y i ≤ error B y i ^ 2 ∧
            error B y i ^ 2 ≤ sqCost B*((n:ℝ)^(-1+4*r.γ)+
               traceFee r B u.A * (Real.log n / n) * row P B u.A i)) ∧
          (1/(n:ℝ))*∑ i, error B y i ^ 2 ≤ bound B r u n (pairs P B u) ∧
          bound B r u n (pairs P B u) ≤ endRate B r u D n ∧
          endRate B r u D n ≤ (n:ℝ)^(-1+ε) := by
  have v := little r B u D hd hg
  obtain ⟨C,_,g⟩ := rows r B u
  refine ⟨v,?_⟩
  filter_upwards [g,tendsto_natCast_atTop_atTop.eventually (v.bound zero_lt_one)]
    with n rate now term Λ y data
  obtain ⟨start,P,o,p⟩ := data
  obtain ⟨hn,hc,x⟩ := p.graphs
  have g := at_first o delta term p.tests x
  have d := rate y P o start g.2.2
  have nn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ⟨x₁,x₂,x₃⟩ := weights dp o p.tests g.1
  refine ⟨P,hn,hc,o,x₁,x₂,x₃,primitive nn o d,mean nn d,bounded dp o p.tests g.1,?_⟩
  rw [one_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)] at now
  exact (le_abs_self _).trans now

end
end CoulombR12.RateDetails
