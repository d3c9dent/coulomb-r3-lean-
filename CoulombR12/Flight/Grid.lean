import CoulombR12.Flight.Medium

/-! A finite partition of the moderate range, independent of the number of particles. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Flight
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

open CoulombR3.Section3.Stop (Decay)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
variable {z : PhasePoint} {X₀ : Set (State n)}
    {x₁ : X} {K : Set PhasePoint}
open Restoration (R Rp)
variable {p : ℝ} {E : Set PhasePoint} {x₀ : PhasePoint}

/-- A fixed mesh in the exponent. Its cost is uniform in n. -/
def gap : ℝ := 0.00000001
def endpoint (k : ℕ) := min (1-h₀) (little + k*gap)
lemma endpoint_zero : endpoint 0 = little := by norm_num [endpoint,little,h₀]
lemma endpoints (k : ℕ) : little ≤ endpoint k ∧ endpoint k ≤ 1-h₀ :=
  ⟨le_min (by norm_num [little,h₀]) (le_add_of_nonneg_right (by unfold gap;positivity)),min_le_left ..⟩
lemma step (k : ℕ) : endpoint (k+1) - gap ≤ endpoint k := by
  have m : 0 < gap := by norm_num [gap]
  rw [endpoint,endpoint,Nat.cast_succ]
  exact le_min ((sub_le_self _ m.le).trans (min_le_left ..))
    (by linarith only [min_le_right (1-h₀) (little + ((k:ℝ)+1)*gap)])

lemma grid : ∃ m : ℕ, 0 < m ∧ endpoint m = 1-h₀ := by
  obtain ⟨m,q⟩ := exists_nat_gt ((1-h₀-little)/gap)
  have p : 0 < gap := by norm_num [gap]
  have a := (div_lt_iff₀ p).mp q
  refine ⟨m+1,by omega,min_eq_left ?_⟩
  rw [Nat.cast_succ];linarith

theorem choose (c : endpoint m = 1-h₀) (ne : ¬Light B T A i little)
    (u : Light B T A i (1-h₀)) :
    ∃ j : Fin m, Light B T A i (endpoint (j.val+1)) ∧
      ¬Light B T A i (endpoint (j.val+1)-gap) := by
  classical
  have t : ∃ k, Light B T A i (endpoint k) := ⟨m,c.symm ▸ u⟩
  have tm : Nat.find t ≤ m := Nat.find_min' t (by rwa [c])
  have v := Nat.find_spec t
  obtain ⟨k,l⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find t ≠ 0 by
    intro z;rw [z,endpoint_zero] at v;exact ne v)
  rw [l] at v tm
  refine ⟨⟨k,by omega⟩,v,?_⟩
  intro h
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.isLt |>.trans' (Nat.succ_pos _))
  exact Nat.find_min t (show k < Nat.find t by omega)
    fun j ne => (h j ne).trans (Real.rpow_le_rpow_of_exponent_le nn (step k))

end
end CoulombR12.Flight
