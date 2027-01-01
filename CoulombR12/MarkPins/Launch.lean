import CoulombR12.MarkPins.Block
import CoulombR12.MarkPins.Lag

/-! At a positive separate pin the velocity and time belong to one integrated test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Returns Passages
open Initial (lag lag_pos ud Parent probe)
variable {n k : ℕ} {a T P Q p r R s t u d ψ L D C : ℝ} {F : FlowData a T}
    {J K K' E : Set PhasePoint} {x y z w : PhasePoint}
attribute [local irreducible] Density.move
open LaunchTest (event ordinary)
open Exceptional (contacts)

lemma positive {e : PhasePoint} (hu : u ∈ Icc 0 T)
    (pp : 0 < P) (h : J ⊆ K) (pr : Parent F K K' L D k n z)
    (g : reserve F P ≤ probe n) (b : ‖e.1‖ ≤ 2*widen F P)
    (m : signal F J P (child F u z e) z) :
    (u,e.2) ∈ accepted F K' n z := by
  obtain ⟨j,t,ht,l,r⟩ := distant m u
  let y := F.toDensity.move 0 u z
  let x := y + e
  have q : dist x.1 y.1 ≤ 2*widen F P := by
    rw [dist_eq_norm]
    change ‖y.1 + e.1 - y.1‖ ≤ _
    rwa [add_sub_cancel_left]
  have a : x.2 ∈ contacts F.toDensity (enlarged J P) (u,x.1)
      (ordinary F.toDensity z) (lag F/2) (widen F P) (Icc 0 T) := by
    refine ⟨t,ht,ht,j,l,?_⟩
    change dist (F.toDensity.move u t x).1 (F.toDensity.move 0 t z).1 ≤ _
    rw [← F.toDensity.move_comp hu F.origin ht x]
    exact r
  have f := LaunchTest.contact_transfer hu q (reserve_buffer h pr g pp)
    (le_trans (le_add_of_nonneg_left pp.le) g) a
  change (u,e.2 + y.2) ∈ event F.toDensity K' (lag F/2) (probe n) T
    (ordinary F.toDensity z) (ordinary F.toDensity z)
  rw [add_comm]
  exact ⟨hu,hu.2,f⟩

lemma accepts (pr : Parent F K K' L D k n z) (cp : 0 < C) (rp : 0 < r) :
    (volume.prod (roughPinVelocityLaw C)) (accepted F K' n z) ≤
      volume (Icc 0 T) * ENNReal.ofReal (257 * unitBallVolumeR3 * r^2) +
      ENNReal.ofReal r⁻¹ * ENNReal.ofReal (LaunchTest.tolerance n) :=
  LaunchTest.pin_cost pr.range cp rp pr.curve pr.passes (meas_velocity F z) (fun _ i => i)

lemma accepted_volume (pr : Parent F K K' L D k n z) :
    volume (accepted F K' n z) ≤ ENNReal.ofReal (LaunchTest.tolerance n) := by
  unfold accepted
  apply ((LaunchTest.translate_volume (meas_velocity F z)).measure_preimage_le _).trans
  rw [LaunchTest.reg_volume _ pr.range]
  exact ENNReal.ofReal_le_ofReal ((LaunchTest.reg_le pr.curve).trans pr.passes)

end
end CoulombR12.MarkPins
