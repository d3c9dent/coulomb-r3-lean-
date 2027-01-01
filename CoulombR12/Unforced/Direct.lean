import CoulombR12.Unforced.Transit

/-! The physical path stays uniformly close to the kicked flow from every averaged point. -/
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

def grain (n : ℕ) := Primitive.price full n

lemma grain_pos (np : 0 < (n:ℝ)) : 0 < grain n := Real.rpow_pos_of_pos np _

lemma smaller (nn : 1 ≤ (n:ℝ)) : Restoration.R Flight.precision n ≤ grain n := by
  apply Real.rpow_le_rpow_of_exponent_le nn
  norm_num [Flight.precision,Primitive.full]

lemma step_le (nn : 1 ≤ (n:ℝ)) : Kick.step n ≤ grain n := by
  apply Real.rpow_le_rpow_of_exponent_le nn
  norm_num [Primitive.full]

def expense (F : FlowData a T) (w : Coordinates.Range) :=
  Real.exp (1+F.C) * (2+2*(2+2*(bulkK0 w.β:ℝ)))

lemma expense_pos (F : FlowData a T) (w : Coordinates.Range) : 0 < expense F w := by
  unfold expense;positivity

include h acc sig in
theorem direct (d : dist z (x.val i) ≤ Restoration.R Flight.precision n) (ht : t ∈ Icc 0 B.t₁) :
    dist (actual F.origin.2 i x t) (travel F sig.int z t).1 ≤ expense F w * grain n := by
  let Y : RoughLeg (Icc (-a) T) F.base.E g :=
    RoughLeg.ofSpatialFlow (Window.canonical F.toDensity) (Primitive.center F) sig.int.integrableOn z
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ut : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans h.first.mem.2⟩
  rw [←h.orbit.input,Prod.dist_eq] at d
  have a₀ := max_le_iff.mp (d.trans (smaller nn))
  have v : Primitive.delta (F:=F) B i Y 0 ≤ 2*grain n := by
    change ‖B.x i 0-(travel F sig.int z 0).1‖ + ‖B.v i 0-(travel F sig.int z 0).2‖ ≤ _
    rw [zero,two_mul,←dist_eq_norm,←dist_eq_norm,dist_comm _ z.1,dist_comm _ z.2]
    exact add_le_add a₀.1 a₀.2
  have e : run x.val t = history B t := by
    rw [h.orbit.physical.realized ht,h.orbit.input]
  rw [LaunchTest.actual_apply _ _ _ ut,e,dist_eq_norm]
  refine le_trans (b:=Primitive.delta (F:=F) B i Y t)
    (le_add_of_nonneg_right (norm_nonneg _))
    ((Primitive.advance h Y acc sig (left_mem_Icc.mpr h.pos.le) ht).trans ?_)
  rw [expense,mul_assoc,add_mul (2:ℝ) _ (grain n),mul_assoc (2:ℝ)
    (2+2*(bulkK0 w.β:ℝ)) (grain n)]
  have u : Real.exp ((1+F.C) * |t-0|) ≤ Real.exp (1+F.C) := by
    rw [sub_zero,abs_of_nonneg ht.1]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (by linarith [F.pos]) (ut.2.trans F.hT))
  exact mul_le_mul u (add_le_add_left v _) (add_nonneg (Primitive.delta_nn Y)
    (mul_nonneg (by norm_num) (Primitive.cost_nn _ _))) (Real.exp_pos _).le

end
end CoulombR12.Unforced
