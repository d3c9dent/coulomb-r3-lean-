import CoulombR12.CycleLocal.Orbit

/-! Free shear agrees with the same flow through and before time zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLocal
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}

lemma negative (F : FlowData a T) (H : Force T) (h : t ∈ Icc (-a) T) (ht : t ≤ 0)
    (x : PhasePoint) : (run F H).atPhase x t = Background.shear t x := by
  let B := Window.canonical F.toDensity
  let U := run F H
  let Y := RoughLeg.ofSpatialFlow B (zero_mem F) (extInt H) x
  have a₀ : Y.x 0 = x.1 := congrArg Prod.fst (U.initial (zero_mem F) x)
  have b₀ : Y.v 0 = x.2 := congrArg Prod.snd (U.initial (zero_mem F) x)
  have v (s : ℝ) (hs : s ∈ Icc (-a) T) (l : s ≤ 0) : Y.v s = x.2 := by
    have y : (∫ r in s..(0:ℝ), B.value r (Y.x r) + extForce H r) = ∫ _ in s..(0:ℝ), (0:R3) := by
      apply intervalIntegral.integral_congr_Ioo_of_le l
      intro r hr
      have e : r ∉ Icc 0 T := fun e => hr.2.not_ge e.1
      simp [B,Window.canonical,RoughFieldData.extend,e,extForce]
    rw [←Y.v_equation s hs 0 (zero_mem F),intervalIntegral.integral_zero,b₀] at y
    exact (sub_eq_zero.mp y).symm
  have j : (∫ r in t..(0:ℝ), Y.v r) = (∫ _ in t..(0:ℝ), x.2) :=
    intervalIntegral.integral_congr fun r hr =>
      v r (uIcc_subset_Icc h (zero_mem F) hr) (hr.2.trans (max_le ht le_rfl))
  rw [← Y.x_equation _ h _ (zero_mem F),a₀,intervalIntegral.integral_const,zero_sub,neg_smul] at j
  apply Prod.ext
  case snd => exact v t h ht
  change Y.x t = x.1 + t • x.2
  rw [sub_eq_iff_eq_add] at j; rw [j]; abel

lemma orbit_eq (F : FlowData a T) (H : Force T) (h : t ∈ Icc (-a) T) (x : PhasePoint) :
    orbit F.toDensity H t x = (run F H).atPhase x t := by
  rcases lt_or_ge t 0 with p|p
  · rw [drift _ _ p,negative F H h p.le]
  rw [direct _ _ p,positive F H ⟨p,h.2⟩]

end
end CoulombR12.CycleLocal
