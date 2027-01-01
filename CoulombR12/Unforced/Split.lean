import CoulombR12.Unforced.Transit

/-! Transfer outside the impulse window and pay the discarded launch slab once, uniformly in the target. -/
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

def BeforeAfter (Y Y₁ Y₂ : Curve) (s τ u r : ℝ) :=
  (∀ t ∈ Icc 0 s, t ≤ τ-u → dist (Y t) (Y₁ t) ≤ r) ∧
  (∀ t ∈ Icc 0 s, τ+u ≤ t → dist (Y t) (Y₂ t) ≤ r)

theorem separate (f : BeforeAfter Y Y₁ Y₂ s τ u r)
    (k : LaunchTest.buffer K K' (growth P*r)) (z : growth P*r+p₁ ≤ p₂) (up : 0 ≤ u) :
    reg P K L d p₁ s Y Z₀ ≤ reg P K' L d p₂ T Y₁ Z₀ + reg P K' L d p₂ T Y₂ Z₀ +
      LaunchTest.constant P L * (2*u) := by
  have m : event P K d p₁ s Y Z₀ ⊆ (event P K' d p₂ T Y₁ Z₀ ∪ event P K' d p₂ T Y₂ Z₀) ∪
      Icc (τ-u) (τ+u) ×ˢ univ := by
    rintro e ⟨a,b,c⟩
    by_cases h : e.1 ≤ τ-u
    · exact .inl (.inl ⟨a,a.2,LaunchTest.contact_transfer a (f.1 _ ⟨a.1,b⟩ h) k z c⟩)
    by_cases l : τ+u ≤ e.1
    · exact .inl (.inr ⟨a,a.2,LaunchTest.contact_transfer a (f.2 _ ⟨a.1,b⟩ l) k z c⟩)
    exact .inr ⟨⟨le_of_not_ge h,le_of_not_ge l⟩,trivial⟩
  have g := slab_cost P L (show τ-u ≤ τ+u by linarith)
  rw [show τ+u-(τ-u) = 2*u by ring] at g
  exact (measureReal_mono m).trans
    ((measureReal_union_le ..).trans (add_le_add (measureReal_union_le ..) g))

theorem split (f : BeforeAfter Y Y₁ Y₂ s τ u r)
    (k : LaunchTest.buffer K K' (growth P*r)) (z : growth P*r+p₁ ≤ p₂) (up : 0 ≤ u)
    (dn : 0 ≤ D) (pn : 0 ≤ p₁) (rn : 0 ≤ r)
    (h₁ : test P K' L d D m p₂ Y₁ T ≤ C) (h₂ : test P K' L d D m p₂ Y₂ T ≤ C) :
    test P K L d D m p₁ Y s ≤ 2*C + LaunchTest.constant P L*(2*u) := by
  have cn := LaunchTest.nn.trans h₁
  have pq : p₁ ≤ p₂ := le_trans
    (le_add_of_nonneg_left (mul_nonneg (growth_pos P).le rn)) z
  rw [two_mul C]
  refine test_le (by positivity [LaunchTest.cn P L]) ?_
  intro Z v
  have a := good_mono P dn pn pq m v
  exact (separate f k z up).trans
    (add_le_add_left (add_le_add ((reg_le a).trans h₁) ((reg_le a).trans h₂)) _)

end
end CoulombR12.Unforced
