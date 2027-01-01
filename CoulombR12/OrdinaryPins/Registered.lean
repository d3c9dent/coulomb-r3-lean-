import CoulombR12.OrdinaryPins.Actual
import CoulombR12.OrdinaryPins.Margin

/-! After clearing the excluded set, the radius bound and the estimate including the box error hold at the very same actual measured time. -/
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

theorem registered (pt : ForceTree.Point F A hn hc i l e.1 d)
    (s : Pin P i l e) (h : ‖e.2 - Restoration.segment P i l e.1‖ ≤ 2*boxScaleP0 n v)
    (vel : 4 * sharp n ≤ cut n)
    (d₁ : Excisions.gap n < |e.1|) (v₁ : cut n < ‖e.2.2‖) :
    0 < e.1 ∧ Late P i l e ∧
    P.r i l e.1 ≤ (n:ℝ)^(-(1/2:ℝ)+d) /
      (Real.sqrt (ForceTree.weight F A hn hc i l) * P.qScale i l e.1) ∧
    (n:ℝ)^(-(1/2:ℝ)+d) / (Real.sqrt (ForceTree.weight F A hn hc i l) * P.qScale i l e.1)
      ≤ 2*(n:ℝ)^exponent d ∧
    ‖e.2.1‖ ≤ 2*(n:ℝ)^exponent d + 2*boxScaleP0 n v := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨p,k⟩ := cleared nn s d₁ v₁
  have eq : Monitor.α₀ = Fan.α₀ := by norm_num [Fan.α₀,Fan.β₀,Fan.γ₀,Monitor.α₀]
  have lo := pt.present
  rw [eq] at lo
  obtain ⟨l₁,l₂⟩ := point (zero_lt_one.trans_le nn) (speed nn vel k v₁) lo (at_pin pt k)
  refine ⟨p,k,l₁,l₂,?_⟩
  have f : ‖e.2-(history P e.1 i-history P e.1 l)‖ ≤ 2*boxScaleP0 n v := by
    simpa only [Restoration.segment,Restoration.castPin,min_eq_right p.le,
      zero_smul,add_zero,PinMoment.pin,max_eq_left p.le,Prod.mk.eta] using h
  have y : ‖e.2.1 - (P.x i e.1 - P.x l e.1)‖ ≤ 2*boxScaleP0 n v :=
    (norm_fst_le (e.2-(history P e.1 i-history P e.1 l))).trans f
  rw [add_comm]
  exact (norm_le_norm_sub_add ..).trans (add_le_add y (l₁.trans l₂))

end
end CoulombR12.OrdinaryPins
