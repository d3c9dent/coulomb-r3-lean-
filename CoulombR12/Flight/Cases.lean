import CoulombR12.Flight.Grid
import CoulombR12.Flight.Tree

/-! Reduction of the stopped launch occurrence to a bounded list of specifications. -/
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
open SimpleGraph
variable {J : (⊤ : SimpleGraph (Fin n)).Subgraph} {e : Sym2 (Fin n)}
  {l : Sym2 (Fin n) → LocalEdge B}

def Moderate (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (A : Graph.Settings) (l : Sym2 (Fin n) → LocalEdge B)
    (c₀ d₁ D₁ : ℝ) (m₁ : ℕ) (x : Free n) (i : Fin n) (j : Fin m) :=
  Light B T A i (endpoint (j.val+1)) ∧
  Fails F S c₀ d₁ D₁ m₁ x i B.t₁ (fine n) ∧
  ∃ J e, Tree F A l i (endpoint (j.val+1)-gap) J e

def Large (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (A : Graph.Settings) (l : Sym2 (Fin n) → LocalEdge B)
    (c₀ d₁ D₁ : ℝ) (m₁ : ℕ) (x : Free n) (i : Fin n) :=
  Fails F S c₀ d₁ D₁ m₁ x i B.t₁ (coarse n) ∧
  ∃ J e, Tree F A l i (1-h₀) J e

theorem cases (h : Stopped F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) hn hc x)
    (dn : 0 ≤ D₁) (c : endpoint m = 1-h₀)
    (l : ∀ i, Light B T A i little → ¬Fails F S c₀ d₁ D₁ m₁ x i B.t₁ (fine n))
    (q : launching F A (monitor F S c₀ d₁ D₁ m₁ n) (labels hn hc) x B.t₁) :
    ∃ i, (∃ j : Fin m, Moderate F S A (labels hn hc) c₀ d₁ D₁ m₁ x i j) ∨
      Large F S A (labels hn hc) c₀ d₁ D₁ m₁ x i := by
  obtain ⟨i,u|⟨v,y⟩⟩ := q
  · refine ⟨i,?_⟩
    by_cases b : Light B T A i (1-h₀)
    · obtain ⟨j,z,b'⟩ := choose c (fun a => l i a u) b
      exact .inl ⟨j,z,u,single h b'⟩
    have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact .inr ⟨raise dn nn u,single h b⟩
  exact ⟨i,.inr ⟨y,tracked h v⟩⟩

end
end CoulombR12.Flight
