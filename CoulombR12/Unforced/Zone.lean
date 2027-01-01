import CoulombR12.Unforced.Split
import CoulombR12.Unforced.Tails
import CoulombR12.Unforced.Direct

/-! A single exceptional set controls both free trajectories, with a margin for the missing time slab. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unforced
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open TreeVolume
open Primitive (Signal Accurate full)
open Flight (Billed)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
open scoped Interval
variable {p : RoughPin} {z : PhasePoint} {g : ℝ → R3} {P : Density T}
    {τ Q y₀ u ξ : ℝ} {U : Pins.Calibration} {K₀ : KeplerSolution}
    {r₀ : LocalEdge B} {H : Force T}
attribute [local irreducible] Force.go

open LaunchTest (law event reg slab_cost reg_le test_le)
variable {K K' : Set PhasePoint} {Y Y₁ Y₂ Z₀ : Curve} {b₁ b₂ p₁ p₂ : ℝ}
    {E : Set PhasePoint}

def margin (p : ℝ) := p^(0.000001:ℝ)

lemma coarse_pos (np : 0 < (n:ℝ)) : 0 < coarse n := Real.rpow_pos_of_pos np _

lemma step_small (nn : 1 ≤ (n:ℝ)) : Kick.step n ≤ margin (2*coarse n) := by
  have np := zero_lt_one.trans_le nn
  have y : coarse n ≤ 2*coarse n := by linarith [coarse_pos np]
  refine le_trans ?_ (Real.rpow_le_rpow (coarse_pos np).le y (by norm_num : (0:ℝ) ≤ 0.000001))
  rw [coarse,←Real.rpow_mul np.le]
  exact Real.rpow_le_rpow_of_exponent_le nn (by norm_num)

lemma room (cn : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C * grain n ≤ coarse n :=
  tendsto_natCast_atTop_atTop.eventually
    (Route.constants C cn (by norm_num [Primitive.full] :
      -Primitive.full.loss < -(0.001:ℝ)))

structure Zone (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (c₀ d₁ D₁ : ℝ) (m₁ n : ℕ) (C L : ℝ) (E : Set PhasePoint) : Prop where
  cost : Billed C (2*coarse n) E
  paid : 2*(C*margin (2*coarse n)) + LaunchTest.constant F.toDensity (bound F c₀) *
    (2*Kick.step n) < LaunchTest.tolerance n
  holds : ∀ z, ‖z‖ ≤ L → z ∉ E →
    test F.toDensity (region F S c₀ n 3) (bound F c₀) d₁ D₁ m₁ (2*coarse n)
      (ordinary F.toDensity z) T ≤ C*margin (2*coarse n)

theorem zones (h : returnCondition W F.toDensity) (safe : Flight.Safe F S c₀)
    (cp : 0 < c₀) (dn : 0 ≤ D₁) (dp : 0 < d₁) (m₁ : ℕ) (l : bound F c₀ ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ E, Zone F S c₀ d₁ D₁ m₁ n C L E := by
  have ln : 0 ≤ L := (Comparison.range F S cp 0 3 le_rfl).nn.trans l
  obtain ⟨C,v,w⟩ := weighted_exceptional F.origin.2 ln dn dp h S
    (show (0:ℝ) < 0.000004 by norm_num) m₁
  let K := LaunchTest.constant F.toDensity (bound F c₀)
  refine ⟨C,v,?_⟩
  filter_upwards [w,LaunchTest.budget (2*C+2*K),eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (Route.constants 2 (by norm_num)
      (show -(0.001:ℝ) < -0.000004 by norm_num))] with n u b nn upper
  have np : 0 < (n:ℝ) := by exact_mod_cast nn
  have pp := mul_pos (show (0:ℝ)<2 by norm_num) (coarse_pos np)
  have k := Comparison.range F S cp n 3 le_rfl
  obtain ⟨E,m,f,y,e⟩ := u _ k.closed (fun z a => (k.bound z a).trans l)
    (safe n) (2*coarse n) pp upper
  refine ⟨E,⟨m,f,y⟩,?_,?_⟩
  · have z := mul_le_mul_of_nonneg_left (step_small (by exact_mod_cast nn : 1 ≤ (n:ℝ)))
      (LaunchTest.cn F.toDensity (bound F c₀))
    have q := b _ pp upper
    unfold K at q
    unfold margin at *
    linarith only [z,q]
  intro z a c
  refine test_le (by unfold margin;positivity) ?_
  intro Z₀ u
  rw [LaunchTest.full _ k F.origin.2]
  exact e _ a c _ u

end
end CoulombR12.Unforced
