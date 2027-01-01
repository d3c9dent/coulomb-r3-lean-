import CoulombR12.TreeReturns.Slack
import CoulombR12.UnmarkedTable.Fixed

/-! Uniform comparison tolerance at a single prescribed force and both visit bounds. Allow a full extra μ₁ in the rounded lower bounds on the two velocities and the maximal exponent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CycleReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}
open CoulombR12.Tree (μ₀)
variable {q μ γ : ℝ} {U : Returns.Force T}

open Marks (raw wide)
open UnmarkedTable (fixedP)

theorem compare (mp : 0 < μ) (C r : ℝ) (cn : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, ∀ Q q : ℝ, N^(-(3*μ)) ≤ Q → N^(-(33*μ)) ≤ q →
      C * Real.log N^r * (raw N (2*μ) + radius N Q + wide N (2*μ) q) ≤
        fixedP N μ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Route.absorb (3*C) r (by positivity) (show -(1/2:ℝ)+19*μ < -(1/2)+24*μ by linarith)]
      with N nn m Q q low hi
  have s := FixedForce.radius_le nn low
  have u := FixedForce.upper nn hi (2*μ)
  have i : raw N (2*μ) ≤ raw N (19*μ) := FixedForce.mono nn (by linarith)
  have j : radius N Q ≤ raw N (19*μ) := s.trans (FixedForce.mono nn (by linarith))
  have k : wide N (2*μ) q ≤ raw N (19*μ) := u.trans (FixedForce.mono nn (by linarith))
  have e := add_le_add (add_le_add i j) k
  have l := Real.log_nonneg nn
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ C * Real.log N^r)).trans ?_
  unfold fixedP raw
  refine le_trans ?_ m
  exact le_of_eq (by ring)

theorem large {B : VlasovBackground} (cal : Calibration B) (S : Graph.Settings) :
    ∀ᶠ N : ℝ in atTop, ∀ {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {x : ℝ},
      P.N = N → cal.Applies e → N^x ≤ 2*Dates.mass B S e → N^(-(33*μ₁)) ≤ e.initialScale →
      μ₀-μ₁ ≤ x → N^(μ₀/2) ≤ primary e := by
  filter_upwards [TreeReturns.tall cal S PaperPowers.room.1] with N ok n P e x np i l sp u
  apply ok np i l sp
  have m : 1000*μ₁ ≤ μ₀ := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η]
  linarith only [u,m,PaperPowers.room.1]

theorem two (nn : 1 ≤ N) (mp : 0 < μ) (t : τ ≤ μ/100) (u : v ≤ μ/10)
    (speed : N^(-(3*μ)) ≤ Q) :
    radius N Q ≤ raw N (2*μ) ∧ wide N (v/40+τ) Q ≤ raw N (2*μ) :=
  ⟨(FixedForce.radius_le nn speed).trans (FixedForce.mono nn (by linarith)),
    (FixedForce.upper nn speed _).trans (FixedForce.mono nn (by linarith))⟩

end
end CoulombR12.CycleReturns
