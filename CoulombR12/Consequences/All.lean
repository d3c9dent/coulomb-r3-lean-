import CoulombR12.Consequences.Joint
import CoulombR12.PathLaw.Singular

/-! Consequences accompanying the weighted theorem, including singularity on path space. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Consequences
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Particles
open CoulombR3.Section4.Main (iid SolvesA RatesOn OnEvent W₂ variation MomentLimit PathLimit)
open CoulombR3.Section4.MeanField
open Asymptotics
variable {n k : ℕ} {T ε C d : ℝ} {P : Density T} {Φ : ℝ → PhasePoint → PhasePoint}
    {f₀ : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}

open Returns (Weights Hypotheses)
open CoulombR3.Section4.Main (reference)
open CoulombR3.Section4.Marginal (tv)

/-- The uniform, growing-order and path-space consequences on a single
choice of the original characteristics in physical units. -/
theorem corollaries (I : C11.Datum) (P : Density T) (e : P.f 0 = I.p)
    (tp : 0 < T) (W : Weights) (hw : Hypotheses W P) :
    ∃ Φ : ℝ → PhasePoint → PhasePoint, ∃ hΦ : Continuous (uncurry Φ),
      Main.Dynamics I.p P Φ ∧
      (∀ ε : ℝ, 0 < ε → ε < 1/12 → Conclusions I.p P.f hΦ T ε ∧
        ∀ m : ℕ → ℕ, ((fun n => (m n:ℝ)) =o[atTop] fun n => (n:ℝ)^((1-ε)/2)) →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, 1 ≤ m n → ∀ u : m n ≤ n,
          bulkSupOn (variation I.p P.f u) T < δ) ∧
      (∀ δ : ℝ, 0 < δ → Tendsto
        (fun n => (iid I.p n).real {x | δ ≤ bulkSupOn (W₂ P.f x) T}) atTop (𝓝 0)) ∧
      (∀ k : ℕ, Joint I.p P.f T k) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ i : Fin n,
        tv ((iid I.p n).map (PathLaw.actual T i)) ((phaseDensity I.p).map (reference hΦ T)) = 1) := by
  let _ := I.prob
  obtain ⟨_,Φ,hΦ,dyn,c⟩ := weighted_of_rates I P e tp W hw
  refine ⟨Φ,hΦ,dyn,fun ε ep es => ⟨c ε ep es,growing (c ε ep es).rates⟩,
    empirical tp.le (c (1/24) (by norm_num) (by norm_num)).rates,?_,
    fun _ hn => PathLaw.one_label I hΦ tp dyn hn⟩
  rw [← e]
  exact fixed_joint P tp W hw

end
end CoulombR12.Consequences
