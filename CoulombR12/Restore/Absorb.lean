import CoulombR12.Restore.Primitive
import CoulombR12.Restore.Assemble

/-! Absorption at any target diameter whose allowance pays for the primitive input on the retained set. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

open Restoration (width width_nn Bridges count_trail linkAt no_repeat deleted_bill Close segment backwards
  edge_eq dv err_c phase_nn apart)
variable {X M₀ u₀ : ℝ} {J₀ : SimpleGraph H.verts}

open PinMoment (hν)
variable {E G H₀ R₁ : ℝ}

open Restoration (fraction)
variable {P₀ C₀ : ℝ}

def easy (w : Coordinates.Range) (B : VlasovBackground) (Z D v : ℝ) (k b : ℕ) (n : ℕ) :=
  originCost w B Z k b * (2*(width D n+1)*fraction v n) ≤ 1/2

lemma easy_event (w : Coordinates.Range) (B : VlasovBackground) (Z : ℝ) (k b : ℕ)
    (dp : 0 < D) (vp : 0 < v) :
    ∀ᶠ n : ℕ in atTop, easy w B Z D v k b n := by
  have op : 0 < originCost w B Z k b := Real.exp_pos _
  have l := eventually_log_mul_rpow_small (by positivity : 0 < 3*v)
    (by positivity : 0 ≤ originCost w B Z k b * (2*(100*D+1))) (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually l,eventually_ge_atTop 3] with n q h
  have a := one_lt_log_of_three_le (show 3 ≤ (n:ℝ) by exact_mod_cast h)
  unfold easy Restoration.width fraction
  change originCost w B Z k b * (2*(100*D+1))*Real.log n*(n:ℝ)^(-(3*v)) ≤ 1/2 at q
  linarith only [q,mul_nonneg (mul_nonneg op.le (sub_nonneg.mpr a.le))
    (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (-(3*v)))]

def Small (w : Coordinates.Range) (cal : Calibration B) (M D Z : ℝ) (k b n : ℕ) :=
  ∀ r ≤ w.g, Bound w cal r M D n ∧ easy w B Z D (last w r/6) k b n

lemma small (w : Coordinates.Range) (cal : Calibration B) (M Z : ℝ) (k b : ℕ) (dp : 0 < D) :
    ∀ᶠ n : ℕ in atTop, Small w cal M D Z k b n := by
  unfold Small
  refine (eventually_all_finite (Set.finite_Iic w.g)).mpr (fun r _ => ?_)
  exact (tendsto_natCast_atTop_atTop.eventually (threshold w cal r M dp)).and
    (easy_event w B Z k b dp (div_pos (last_pos w r) (by norm_num)))

lemma fit_box (n₁ : 1 ≤ N) (h : Scales.maximum w ≤ η) (l : η ≤ d) (r : ℕ) :
    R η N + 0 ≤ N^(-last w r) * boxScaleP0 N d := by
  have n₀ := zero_lt_one.trans_le n₁
  rw [add_zero,R,boxScaleP0,← Real.rpow_add n₀,← Real.rpow_add n₀]
  exact Real.rpow_le_rpow_of_exponent_le n₁ (by linarith only [h,l,last_lt w r,last_pos w r])

lemma fit_error (n₁ : 1 ≤ N) (x : 0 ≤ P₀) (a : 0 ≤ Y)
    (gap : loss B w r < last w r/2) (ok : R η N + L ≤ N^(-last w r) * P₀) :
    N^loss B w r * baseError w r η L Y N ≤ fraction (last w r/6) N * (P₀+Y) := by
  have p := zero_lt_one.trans_le n₁
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left ok (N^(-last w r)*Y))
    (Real.rpow_nonneg p.le _)) ?_
  rw [← mul_add,← mul_assoc,← Real.rpow_add p,fraction]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le n₁
    (by linarith only [gap])) (add_nonneg x a)

def finalCost (w : Coordinates.Range) (B : VlasovBackground) (Z : ℝ) (k b : ℕ) (C C₀ : ℝ) :=
  1+2*originCost w B Z k b*((2*w.g:ℕ)*C+C₀)

lemma final_pos (w : Coordinates.Range) (B : VlasovBackground) (Z : ℝ) (k b : ℕ)
    (h : 0 ≤ C) (g : 0 ≤ C₀) : 0 < finalCost w B Z k b C C₀ := by
  unfold finalCost originCost
  positivity

end
end CoulombR12.Restore
