import CoulombR12.LaunchDetails.Variable
import CoulombR12.LaunchDetails.Bins
import CoulombR12.LaunchDetails.Cost

/-! Use exactly v₀ = ψ/2 and the manuscript order of choices, without new sign or smallness assumptions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open Filter Asymptotics
variable {n m : ℕ} {x τ C ψ v N r : ℝ}

open PaperPowers
open Scales (maximum)
variable {J₀ : ℕ} {b η ε γ d₂ e : ℝ} {w : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels

open Returns
variable {W : Weights} {μ : Measure PhasePoint}

theorem comparison (S : Threshold W μ) (h : Earlier w J₀ ψ e)
    (t : Later w b τ η ε γ d₂ e) {X : ℕ → ℝ}
    (bound : ∀ᶠ n in atTop, variable_scale n (X n) (ψ/2) ≤ 1) (C r : ℝ) :
    (fun n : ℕ => C * Real.log (n:ℝ)^r * (n:ℝ)^(-(1/2:ℝ)+X n/2+τ))
      =o[atTop] S.s := by
  have u : τ < ψ/2/10 := by
    linarith only [t.le,h.level.mark,h.marks.pos]
  apply isLittleO_iff.mpr
  intro c cp
  filter_upwards [(negligible S bound u C r).bound cp,eventually_gt_atTop 0] with n a np
  have p : 0 < (n:ℝ) := by exact_mod_cast np
  rwa [mul_assoc _ (variable_scale ..),comparison_eq p] at a

theorem bin (h : Earlier w J₀ ψ e) (t : Later w b τ η ε γ d₂ e)
    {X : ℕ → ℝ} (l : ∀ᶠ n in atTop, (1:ℝ)/10000 ≤ X n ∧ X n ≤ 1-Monitor.h₀)
    (C r : ℝ) :
    let R := fun n : ℕ => Flight.tolerance n (X n)
    LaunchTest.fine =o[atTop] R ∧
    (fun n : ℕ => C * Real.log (n:ℝ)^r * (n:ℝ)^(-(1/2:ℝ)+X n/2+τ)) =o[atTop] R ∧
    (fun n : ℕ => C * Real.log (n:ℝ)^r * R n ^ (1/10^6:ℝ)) =o[atTop] LaunchTest.tolerance := by
  have tp := (margin h t (Nat.zero_le _)).2.2
  refine ⟨fine (l.mono fun _ j => j.1),primitive ?_ C r,flight (l.mono fun _ j => j.2) C r⟩
  filter_upwards [l] with n m
  refine ⟨m.2,?_⟩
  unfold Monitor.h₀ at m
  linarith [m.2]

end
end CoulombR12.LaunchDetails
