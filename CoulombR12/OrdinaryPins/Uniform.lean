import CoulombR12.OrdinaryPins.Registered

/-! Uniform control outside the synchronized excision. The positive date, the p* bound and the p_z bound hold for the same real pin on any witnessing history. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OrdinaryPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Passages
open LaunchPrice (cut scale)
open Initial (ud ud_pos)
open Excisions (gap radius)
open Filter Asymptotics
variable {a T : ℝ} {n : ℕ} {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a T}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {i l : Fin n} {e : RoughPin}
    {N q r w d v C t y α : ℝ}

open ChordData (Late Pin sharp)

theorem uniform (dp : d ≤ 1/100000) (vp : 3*v ≤ 1/10000) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {a T : ℝ} {F : FlowData a T} {P : GroupSystem n}
      {A : Graph.Settings} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
      {V : Type} {f : V → RoughPin} {s : ℝ} {j : V} {i l : Fin n},
      f ∉ Excisions.bad V (max s 0) (Excisions.gap n) (cut n) →
      ForceTree.Point F A hn hc i l (f j).1 d → Pin P i l (f j) →
      ‖(f j).2-Restoration.segment P i l (f j).1‖ ≤ 2*boxScaleP0 n v →
      0 < (f j).1 ∧ Late P i l (f j) ∧ P.r i l (f j).1 ≤ ε * Excisions.radius n ∧
        ‖(f j).2.1‖ ≤ ε * scale n := by
  obtain ⟨a₁,a₂⟩ := pinrad dp vp 2
  filter_upwards [a₁.bound ep,a₂.bound ep,
    Fan.absorb 4 (by norm_num [ud] : -(0.4998:ℝ) < -ud)] with
    n a b c t₀ t₁ F P A hn hc V f s j i l off pt h z
  obtain ⟨d₁,_,v₁,_⟩ := Excisions.outside off j
  obtain ⟨p,k,l₁,l₂,u⟩ := registered pt h z c d₁ v₁
  have r₀ : 0 ≤ Excisions.radius n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have s₀ : 0 ≤ scale n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_of_nonneg s₀] at a
  rw [Real.norm_of_nonneg r₀] at b
  exact ⟨p,k,l₁.trans (l₂.trans ((Real.le_norm_self _).trans b)),
    u.trans ((Real.le_norm_self _).trans a)⟩

end
end CoulombR12.OrdinaryPins
