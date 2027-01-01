import CoulombR12.CoarseDetails.Acceleration

/-! The velocity derivative minus the field and hard signal, integrated from the origin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoarseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section2.Background
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Returns Probe Exceptional Passages Monitor Sync Passages.Angles Route
open Primitive PinMoment
variable {n : ℕ} {a T D R C L N t s K M : ℝ} {F : FlowData a T}
  {B : GroupSystem n} {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}
  {i : Fin n} {V : Type u} [Fintype V] [DecidableEq V]
  {p : V → RoughPin} {b : Frame V a T} {σ : V → Fin n}
  {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
  {g : ℝ → R3} {d : ℝ}
set_option synthInstance.maxSize 8192
attribute [local irreducible] Density.move Force.go

include h in
theorem identity (i : Fin n) (j : Integrable g) (ht : t ∈ Icc 0 B.t₁) :
    (∫ r in (0:ℝ)..t, deriv (B.v i) r - F.base.E r (B.x i r) - g r) =
      bulkRemainderIntegral F.base B i ∅ t - ∫ r in (0:ℝ)..t, g r := by
  have m := uIcc_subset_Icc (left_mem_Icc.mpr h.pos.le) ht
  have a := ((continuous h i).mono m).intervalIntegrable (μ:=volume)
  have c := ((field_cont h i).mono m).intervalIntegrable (μ:=volume)
  rw [origin h i ht,physical_v_sub_eq h.orbit i (left_mem_Icc.mpr h.pos.le) ht]
  change _ = (∫ r in (0:ℝ)..t, forceSum B i r) - _ - _
  rw [← intervalIntegral.integral_sub a c,
    ← intervalIntegral.integral_sub (a.sub c) j.intervalIntegrable,
    intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  exact congrArg (fun v => v - onPath F B i r - g r)
    (acceleration h i (show r ∈ Ioo 0 B.t₁ from ⟨hr.1,hr.2.trans_le ht.2⟩)).deriv

include h in
theorem remainder (acc : Accurate full F r₁ u₀ B) (sig : Signal full B a T C u₀ i g)
    (ht : t ∈ Icc 0 B.t₁) :
    ‖∫ r in (0:ℝ)..t, deriv (B.v i) r - F.base.E r (B.x i r) - g r‖ ≤
      (2 + 2*bulkK0 r₁.β)*(n:ℝ)^(-(1/8:ℝ)) := by
  rw [identity h i sig.int ht]
  have z := Primitive.from_start h acc sig ht
  simpa only [Primitive.cost, Primitive.price,full,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using z

end
end CoulombR12.CoarseDetails
