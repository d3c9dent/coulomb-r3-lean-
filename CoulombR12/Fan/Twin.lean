import CoulombR12.Fan.Two

/-! A common bound for two incident ordinary edges, uniform in the fixed neighbouring trajectories. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

namespace Budget
variable (g : Budget F R d n)
include g

theorem twin (hs : s ∈ Icc 0 T) (hx : Track s (scale n) R X) (hz : Track s (scale n) R Z)
    (w : Launch F J s (radius n) R d (LaunchTest.tolerance n) X Z)
    (v : volume.real (together s (scope n R) X Z) ≤ allowance n)
    (i : ∀ y ∈ U, y ∈ J ∧ y ∈ ordinary F.extended s n X ∧ y ∈ ordinary F.extended s n Z) :
    (Initial.law F.extended).real U ≤ 6*smallCost n := by
  have j : s ≤ F.extended.T := hs.2
  rw [show 6*smallCost n = smallCost n + (smallCost n + 4*smallCost n) by ring]
  apply separately (slow_price g.toPrices g.bound j hx)
  intro E a u
  apply separately (slow_price g.toPrices g.bound j hz)
  intro G b t
  apply g.fast_two hs hx hz w v
  intro y hy
  obtain ⟨l,x,z⟩ := i y (a (b hy))
  obtain ⟨t₁,m,k⟩ := fast g.toPrices x (u y (b hy))
  obtain ⟨t₂,r,q⟩ := fast g.toPrices z (t y hy)
  exact ⟨x.1,l,t₁,m,t₂,r,trivial,k,q⟩

end Budget

lemma budget (F : FlowData a T) (h : F.extended.C0+F.extended.Emax ≤ R)
    (dp : 0 < d) (du : d ≤ 1) (localBound : 2*d ≤ Local.localTime F.extended.L0) :
    ∀ᶠ n in atTop, Budget F R d n := by
  have rn : 0 ≤ R := by linarith [F.extended.hC0,F.extended.hEmax]
  filter_upwards [prices F.extended rn,shrink dp (show -(0.18:ℝ)<0 by norm_num)]
    with n b t
  exact ⟨b,h,du,t,localBound⟩

end
end CoulombR12.Fan
