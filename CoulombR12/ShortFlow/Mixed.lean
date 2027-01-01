import CoulombR12.CycleVisit.Gain
import CoulombR12.Restore.Field

/-! Signed flows and the four-trajectory finite difference of the field, including shear on the negative half-line. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortFlow
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {i j : R3}

lemma field (F : FlowData a T) (t : ℝ) (x y z : R3) :
    ‖(F.field.value t (x+z) - F.field.value t x) -
      (F.field.value t (y+z) - F.field.value t y)‖ ≤ F.M*‖z‖*‖x-y‖ := by
  by_cases h : t ∈ Icc 0 T
  · exact Restore.curvature F _ h x y z
  have hn : 0 ≤ F.M := F.pos
  simp only [FlowData.field,Window.canonical,RoughFieldData.extend,h,ite_false,
    sub_self,norm_zero]
  positivity

lemma mix (F : FlowData a T) (t : ℝ) (x y z w : R3) :
    ‖(F.field.value t x-F.field.value t y) - (F.field.value t z-F.field.value t w)‖ ≤
      F.M*‖(x-y)-(z-w)‖ + F.M*‖x-y‖*‖y-w‖ := by
  have h := field F t y w (x-y)
  rw [add_sub_cancel] at h
  have l := F.field.value_lipschitz t (w+(x-y)) z
  rw [show w+(x-y)-z = (x-y)-(z-w) by abel] at l
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F.field.value t (w+(x-y))-F.field.value t w) _).trans ?_
  rw [sub_sub_sub_cancel_right,add_comm]
  exact add_le_add l h

def phase (F : FlowData a T) (x : PhasePoint) := (run F 0).atPhase x
def path (F : FlowData a T) (x y : PhasePoint) := fun t => phase F x t - phase F y t
def slope (F : FlowData a T) (x y : PhasePoint) (t : ℝ) :=
  ((path F x y t).2,F.field.value t (phase F x t).1 - F.field.value t (phase F y t).1)
def four (F : FlowData a T) (x y z w : PhasePoint) (t : ℝ) :=
  path F x y t - path F z w t

lemma to_coast (F : FlowData a T) (ht : t ∈ Icc (-a) T) (x : PhasePoint) :
    phase F x t = coast F t x := (orbit_eq F 0 ht x).symm

lemma path_eq (F : FlowData a T) (ht : t ∈ Icc (-a) T) (x y : PhasePoint) :
    path F x y t = coast F t x - coast F t y := by
  rw [path,to_coast F ht,to_coast F ht]

lemma short (F : FlowData a T) (x y : PhasePoint) :
    ContinuousOn (path F x y) (Icc (-a) T) ∧ IntegrableOn (slope F x y) (Icc (-a) T) ∧
      ∀ s ∈ Icc (-a) T, ∀ t ∈ Icc (-a) T, path F x y t-path F x y s =
        ∫ u in s..t, slope F x y u := by
  obtain ⟨v,w,h⟩ := F.field.short_difference (zero_mem F) (extInt (0:Force T)) x y
  exact ⟨v,v.snd.integrableOn_Icc.prodMk w,h⟩

lemma slope_max (F : FlowData a T) (x y z w : PhasePoint) (t : ℝ) :
    ‖slope F x y t - slope F z w t‖ ≤
      (1+F.M)*‖four F x y z w t‖ + F.M*‖(path F x y t).1‖*‖path F y w t‖ := by
  have hn : 0 ≤ F.M := F.pos
  have h := mix F t (phase F x t).1 (phase F y t).1 (phase F z t).1 (phase F w t).1
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_snd_le (four F x y z w t)).trans
      ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans
        (le_add_of_nonneg_right (by positivity)))
  exact h.trans (add_le_add (mul_le_mul (by linarith) (norm_fst_le (four F x y z w t))
      (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (norm_fst_le (path F y w t)) (by positivity)))

end
end CoulombR12.ShortFlow
