import CoulombR12.Comparison.Diameter
import CoulombR12.Fan.Present

/-! The physical weight threshold forces a spatial hit by the true chord on its own prefix. Only the elementary q bound by min(1,r) is needed here. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

variable (w : Check F S c d D C n)
  (h : Stopped F r₁ u₀ D₀ Z Λ (monitor F S c d D m n) hn hc x)

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

theorem hit (p : 1 ≤ N) (h : B.r i j t * B.qScale i j t ≤ Fan.inner N) :
    B.r i j t ≤ error N := by
  have e := zero_lt_one.trans_le p
  have ep : 0 < error N := Real.rpow_pos_of_pos e _
  have one : error N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos p (by norm_num)
  have small : Fan.inner N ≤ error N*error N := by
    rw [error,←Real.rpow_add e]
    exact Real.rpow_le_rpow_of_exponent_le p (by norm_num [Fan.γ₀])
  by_contra! v
  have b : error N ≤ B.qScale i j t :=
    le_min one (v.le.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))))
  exact (mul_lt_mul_of_pos_right v ep).not_ge
    ((mul_le_mul_of_nonneg_left b (ep.trans v).le).trans (h.trans small))

theorem present (F : FlowData a T) (u₀ : Graph.Settings) (k₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {H : SimpleGraph (Fin n)} {x : Free n},
      Strong.IsOrbit F.extended x.val B.t₁ B → Grouped F k₀ B H →
      ∀ i j, i ≠ j → (n:ℝ)^(-Monitor.α₀) ≤ bulkWeight B T u₀.A i j →
        ∃ t ∈ Icc 0 B.t₁, dist (B.x i t) (B.x j t) ≤ error n := by
  obtain ⟨n₀,q,e⟩ := Fan.fan_physical_present_hit.{0} F.base u₀.A u₀.ap k₀
  have eq : Monitor.α₀ = Fan.α₀ := by norm_num [Fan.α₀,Fan.β₀,Fan.γ₀,Monitor.α₀]
  filter_upwards [eventually_ge_atTop n₀] with n hn B H x w g i j ne k
  rw [eq] at k
  obtain ⟨t,ht,h⟩ := e hn (S:=trial F.extended n) (G:=H) (ω:=x.val) w g i j ne k
  exact ⟨t,ht,(dist_eq_norm _ _).trans_le (hit (by exact_mod_cast (show 1 ≤ n by omega)) h)⟩

end
end CoulombR12.Comparison
