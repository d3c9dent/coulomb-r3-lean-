import CoulombR12.LaunchPath.Borel

/-! The conditional cost is a Borel function of both outer phases, also on the diagonal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (raw raw_m edge edge_m mass)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E A B : ℝ}
open PairIntegral (sep)

variable (b₀ : Rules F C n) (i j k : Bin n C)

theorem cost_m (l : Bins n C) :
    Measurable (uncurry fun x w => cost b₀ i j x w l) := by
  cases l with
  | nil =>
    have h : Measurable fun e : (((PhasePoint × PhasePoint) × PhasePoint) × ℝ) × ℝ =>
        PathPair.on_path b₀ i j e.1.1.1.1 e.1.1.1.2 e.1.1.2 e.1.2 e.2 :=
      Measurable.ite (FreeLaunch.admitted_m b₀ i j measurable_fst.fst.fst.fst
        measurable_fst.fst.snd measurable_fst.fst.fst.snd measurable_fst.snd measurable_snd)
        ((edge_m F i measurable_fst.fst.fst.fst measurable_fst.fst.snd measurable_fst.snd).mul
          (edge_m F j measurable_fst.fst.snd measurable_fst.fst.fst.snd measurable_snd)) measurable_const
    exact h.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'
  | cons h l =>
    exact integrate_m b₀ i j h l.reverse (P:=fun _ _ _ => True)
      measurable_fst measurable_snd (MeasurableSet.const _)

end
end CoulombR12.LaunchPath
