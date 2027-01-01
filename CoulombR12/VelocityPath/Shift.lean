import CoulombR12.VelocityPath.Move

/-! Two histories with a common ordinary pin transport an initial phase bound across the edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityPath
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
open SimpleGraph Binned
open VelocityTest (radExp Row)
open Restoration (R Rp single one_cont edgeX)
open Restore (Actual unpaid)
variable {e f : LocalEdge B} {Q h η : ℝ} {J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Restoration (distE dy dw)
variable {P : GroupSystem n} {u : Fin n}

def gap (P B : GroupSystem n) (t : ℝ) (i : Fin n) := dist (history P t i) (history B t i)

lemma adjacent :
    gap P B t j ≤ gap P B t i + distE P B i j t := by
  rw [gap,gap,dist_eq_norm,dist_eq_norm]
  have h : ‖(history P t i - history B t i) - (history P t j - history B t j)‖ ≤
      distE P B i j t := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg (dw P B i j t)))
      (le_add_of_nonneg_left (norm_nonneg (dy P B i j t)))
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl h)

def peak (F : FlowData a T) (w : Coordinates.Range) (C : ℝ) :=
  2*errorFee F w + growth F.toDensity*C

def lift (F : FlowData a T) (w : Coordinates.Range) (C : ℝ) :=
  growth F.toDensity * (peak F w C + 8 + 2*errorFee F w)

lemma peak_mono (F : FlowData a T) (w : Coordinates.Range) : Monotone (peak F w) :=
  fun _ _ g => add_le_add le_rfl (mul_le_mul_of_nonneg_left g (growth_pos _).le)

lemma peak_id (F : FlowData a T) (w : Coordinates.Range) (cn : 0 ≤ C) :
    C ≤ peak F w C :=
  (le_mul_of_one_le_left cn (growth_one F.toDensity F.origin.2)).trans
    (le_add_of_nonneg_left (by linarith [fee_pos F w]))

lemma lift_id (F : FlowData a T) (w : Coordinates.Range) (cn : 0 ≤ C) :
    C ≤ lift F w C := by
  have g : C ≤ peak F w C + 8 + 2*errorFee F w :=
    by linarith [peak_id F w cn,fee_pos F w]
  exact g.trans (le_mul_of_one_le_left (cn.trans g) (growth_one F.toDensity F.origin.2))

def step (F : FlowData a T) (w : Coordinates.Range) : ℕ → ℝ
| 0 => 2
| k+1 => lift F w (step F w k)

lemma step_nn (F : FlowData a T) (w : Coordinates.Range) (k : ℕ) : 0 ≤ step F w k := by
  induction k with
  | zero => norm_num [step]
  | succ k ih => exact ih.trans (lift_id F w ih)

lemma step_mono (F : FlowData a T) (w : Coordinates.Range) : Monotone (step F w) :=
  monotone_nat_of_le_succ fun k => lift_id F w (step_nn F w k)

lemma forward (l : Smooth F w P i r) (m : Smooth F w B i r)
    (ht : t ∈ Icc 0 T) (u : t ∈ Icc 0 P.t₁) (v : t ∈ Icc 0 B.t₁)
    (c : gap P B 0 i ≤ C*r) :
    gap P B t i ≤ peak F w C*r := by
  have a : dist (F.toDensity.move 0 t (history P 0 i)) (F.toDensity.move 0 t (history B 0 i))
      ≤ growth F.toDensity*(C*r) := ((F.toDensity.move_lipschitz F.origin ht).dist_le_mul ..).trans
        (mul_le_mul_of_nonneg_left c (growth_pos _).le)
  exact (dist_triangle _ _ _).trans ((add_le_add (l t u)
    ((dist_triangle _ _ _).trans (add_le_add a (by rw [_root_.dist_comm];exact m t v :
      dist (F.toDensity.move 0 t (history B 0 i)) (history B t i) ≤ errorFee F w * r)))).trans_eq
    (by unfold peak;ring))

lemma across (l : Smooth F w P i r) (m : Smooth F w B i r)
    (l' : Smooth F w P j r) (m' : Smooth F w B j r)
    (ht : t ∈ Icc 0 T) (u : t ∈ Icc 0 P.t₁) (v : t ∈ Icc 0 B.t₁)
    (c : gap P B 0 i ≤ C*r) (b : distE P B i j t ≤ 8*r) :
    gap P B 0 j ≤ lift F w C*r := by
  have a := adjacent.trans (add_le_add (forward l m ht u v c) b)
  have e := l' t u
  rw [_root_.dist_comm] at e
  rw [lift,mul_assoc]
  refine (invert F ht).trans (mul_le_mul_of_nonneg_left ?_ (growth_pos _).le)
  exact (dist_triangle _ _ _).trans ((add_le_add e
    ((dist_triangle _ _ _).trans (add_le_add a (m' t v)))).trans_eq (by ring))

end
end CoulombR12.VelocityPath
