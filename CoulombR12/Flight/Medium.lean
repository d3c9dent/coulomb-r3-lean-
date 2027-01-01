import CoulombR12.Flight.Compare

/-! Moderate weights force the entire averaging ball into one measurable exceptional set. -/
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

def Billed (C r : ℝ) (E : Set PhasePoint) :=
  MeasurableSet E ∧ volume E ≠ ⊤ ∧ volume.real E ≤ C*r^(2.03:ℝ)

theorem medium (h : returnCondition W F.toDensity) (safe : Safe F S c₀)
    (sml : w.γ < precision) (δ : w.δ' ≤ w.p.deltaStar) (cp : 0 < c₀)
    (dn : 0 ≤ D₁) (dp : 0 < d₁) (m₁ : ℕ) (A : Graph.Settings) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ χ : ℝ, little ≤ χ → χ ≤ 1-h₀ →
      ∃ E, Billed C (tolerance n χ) E ∧ ∀ {B : GroupSystem n} {w₀ : Targets}
        {D Z : ℝ} {Λ : Finset ℝ} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
        Stopped F w A D Z Λ w₀ hn hc x →
        Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
        Graph.Terminal w D Z n → ∀ i, x.val i ∈ Initial.inner F S n →
        Light B T A i χ → Fails F S c₀ d₁ D₁ m₁ x i B.t₁ (fine n) →
        closedBall (x.val i) (R precision n) ⊆ E := by
  have ln : 0 ≤ bound F c₀ := by unfold bound;linarith [F.hc₀]
  obtain ⟨C,p,q⟩ := LaunchTest.weighted F.origin.2 ln dn dp h S m₁
  refine ⟨C,p,?_⟩
  filter_upwards [q,LaunchTest.bin_scale 1,individual F w A sml,radial F S cp,
    room F S cp (show (0:ℝ) < 0.000004 by norm_num) 1,
    half_fit (growth F.toDensity * (fee F w+growth F.toDensity)),eventually_gt_atTop 0]
      with n g u m r b v hn χ l e
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have cn : 0 ≤ χ := le_trans (by norm_num [little] : 0 ≤ little) l
  have w₁ : tolerance n χ ≤ (n:ℝ)^(-(0.000004:ℝ)) := by
    simpa only [one_mul,tolerance] using u χ (by norm_num [h₀] at e ⊢;exact e)
  obtain ⟨E,me,f,y,c⟩ := g _ (Comparison.range F S cp n 3 le_rfl) (safe n) _
    (show 0 < tolerance n χ by unfold tolerance;positivity) w₁
  refine ⟨E,⟨me,f,y⟩,?_⟩
  intro B w₀ D Z Λ hn hc x st a t i k l₀ bad z j
  by_contra o
  have d := compare st.first.mem.2 (m st a δ t i χ cn l₀) cn nn (mem_closedBall.mp j)
  have v₁ := v χ l e
  rw [mul_assoc] at v₁
  rw [one_mul] at b
  have pn : 0 ≤ fine n := by unfold fine;positivity
  have z₁ := buffer (F:=F) ((le_trans (le_add_of_nonneg_right pn) v₁).trans (w₁.trans b))
  exact (LaunchTest.exclude d z₁ v₁ dn
    (mul_nonneg (add_nonneg (fee_pos ..).le (growth_pos _).le) (scale_nn _ _)) pn st.first.mem.2
    (c _ (r z _ k (mem_closedBall.mp j)) o)).not_ge bad

end
end CoulombR12.Flight
