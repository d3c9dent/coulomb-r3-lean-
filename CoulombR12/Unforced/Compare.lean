import CoulombR12.Unforced.Direct
import CoulombR12.Unforced.Beam
import CoulombR12.Unforced.Split

/-! Two smooth flights suffice on the whole prefix apart from the central slab. -/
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

open Comparison (Facts strongPin)
open Passages.Angles
variable (h : Stopped F w A D Z Λ w₀ hn hc x)
    (facts : Facts cal w A B) (strong : strongPin B T A r₀)
variable (acc : Accurate full F w A B) (sig : Signal full B a T C A i g)

def impact_fee (F : FlowData a T) (w : Coordinates.Range) (C : ℝ) :=
  expense F w + C * growth F.toDensity

lemma impact_fee_nn (F : FlowData a T) (w : Coordinates.Range) (cp : 0 ≤ C) :
    0 ≤ impact_fee F w C :=
  add_nonneg (expense_pos ..).le (mul_nonneg cp (growth_pos _).le)

include sig in
lemma reset_norm (z : PhasePoint) (size : B.N = n) (cp : 0 ≤ C) :
    ‖reset F sig.int z‖ ≤ ‖z‖ + C * growth F.toDensity := by
  have d := follow F sig.int (right_mem_Icc.mpr F.origin.2)
    (left_mem_Icc.mpr F.origin.2) z
  rw [zero,uIoc_of_ge F.origin.2,dist_comm,dist_eq_norm] at d
  have p := Primitive.strength sig size cp
  have y : Ioc 0 T ⊆ Icc (-a) T := Ioc_subset_Icc_self.trans
    (Icc_subset_Icc (Primitive.center F).1 le_rfl)
  have b := (setIntegral_mono_set sig.int.norm.integrableOn
    (Eventually.of_forall fun _ => norm_nonneg _) y.eventuallySubset).trans p
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans
    (d.trans (mul_le_mul_of_nonneg_right b (growth_pos _).le)))

include h acc sig in
theorem comparisons (cp : 0 ≤ C) (v : Ends T n C τ g)
    (d : dist z (x.val i) ≤ Restoration.R Flight.precision n) :
    BeforeAfter (actual F.origin.2 i x) (ordinary F.toDensity z)
      (ordinary F.toDensity (reset F sig.int z)) B.t₁ τ (Kick.step n)
      (impact_fee F w C * grain n) := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have tz := left_mem_Icc.mpr F.origin.2
  have te := right_mem_Icc.mpr F.origin.2
  have p (s) (hs : s ∈ Icc 0 T) (t) (ht : t ∈ Icc 0 B.t₁)
      (m : (∫ r in uIoc s t, ‖g r‖) ≤ C * Kick.step n) :
      dist (actual F.origin.2 i x t) (F.toDensity.move s t (travel F sig.int z s)).1 ≤
        impact_fee F w C * grain n := by
    have r := follow F sig.int hs ⟨ht.1,ht.2.trans h.first.mem.2⟩ z
    rw [Prod.dist_eq] at r
    rw [impact_fee,add_mul,mul_right_comm C]
    exact (dist_triangle _ (travel F sig.int z t).1 _).trans
      (add_le_add (direct h acc sig d ht) (((le_max_left ..).trans r).trans
        (mul_le_mul_of_nonneg_right (m.trans (mul_le_mul_of_nonneg_left (step_le nn) cp))
          (growth_pos _).le)))
  constructor
  · intro t ht m
    have b := p 0 tz t ht (v.left _ ⟨ht.1,ht.2.trans h.first.mem.2⟩ m)
    rw [zero] at b
    exact b
  intro t ht m
  have u : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans h.first.mem.2⟩
  change dist _ (F.toDensity.move 0 t (F.toDensity.move T 0 (travel F sig.int z T))).1 ≤ _
  rw [F.toDensity.move_comp te tz u]
  exact p _ te _ ht (v.right _ u m)

end
end CoulombR12.Unforced
