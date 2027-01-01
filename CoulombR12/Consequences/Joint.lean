import CoulombR12.Convergence.Full
import CoulombR12.Consequences.Limits

/-! The additional fixed-marginal assertion in Proposition (p:tv). -/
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

open CoulombR3.Section4.Main (marginalLaw marginal_eq)
open CoulombR3.Section4.Averages (copies)
open CoulombR3.Section4.Quadratic (jointW2)
open CoulombR3.Section4.Units (divide_clock scaled scaled_cancel third)
open Returns (Weights Hypotheses)

/-- Joint Wasserstein convergence for every fixed number of labels,
uniformly over the original time interval. The cost is the sum of all
squared Euclidean position and velocity costs. -/
def Joint (f₀ : PhasePoint → ℝ) (f : ℝ → PhasePoint → ℝ) (T : ℝ) (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ kn : k ≤ n, ∀ t ∈ Icc 0 T,
    jointW2 (marginalLaw (phaseDensity f₀) kn t) (copies (phaseDensity (f t)) k) < δ

theorem of_fixed {F : Evolution T} (v : F.Valid12 P) (e : P.f 0 = f₀)
    (w : F.Fixed k) : Joint f₀ P.f T k := by
  intro δ dp
  filter_upwards [w.joint δ dp,eventually_gt_atTop (0:ℕ)] with n q np kn t ht
  have a := q kn t ht
  rwa [Evolution.jointDist,Main.initial_eq v (ht.1.trans ht.2) e,Main.law_eq v ht,
    marginal_eq _ np kn ht.1] at a

/-- The additional assertion of Proposition (p:tv) on unscaled intervals. -/
theorem fixed_joint (P : Density T) (tp : 0 < T) (W : Weights) (hw : Hypotheses W P)
    (k : ℕ) : Joint (P.f 0) P.f T k := by
  let a := max 1 T
  have ap : 0 < a := zero_lt_one.trans_le (le_max_left ..)
  have h := divide_clock tp ap
  have t : T/a ≤ 1 := (div_le_one ap).mpr (le_max_right ..)
  let Q := Units.rescale P h
  have g := Units.rescale_hypotheses h (Q:=Q) rfl hw
  let G : FlowData (T/a) (T/a) := ⟨Q,h.stop,le_rfl,t⟩
  have v := ofFlow_valid G Q rfl rfl
  have inv : P.f = scaled (third a)⁻¹ Q.f := by rw [show Q.f = scaled (third a) P.f from rfl,scaled_cancel h.pos]
  have w := Units.frame_valid v h.inverse inv
  have e := (show (0:ℝ) < 1/24 by norm_num)
  have x := (joined G Q rfl e (by norm_num) (Rates.weaken
    (Rates.proposition_rates G _ g e))).2
  exact of_fixed w rfl (Units.fixed v h.inverse (x.fixed k))

end
end CoulombR12.Consequences
