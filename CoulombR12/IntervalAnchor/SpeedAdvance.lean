import CoulombR3.Section3.SpeedAdvance
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.KickFree
import CoulombR12.IntervalAnchor.KickResidual

/-! Generalization of the indicated arguments of CoulombR3.Section3.SpeedAdvance to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : CoulombR12.IntervalBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}
variable (Y₀ : RoughLeg (Kick.spanOnInterval B) L.value 0)

lemma negative_vOnInterval (a : Kick.FieldOnInterval B L) 
    (hs : s ∈ spanOnInterval B) (z : s ≤ 0) : Y₀.v s = Y₀.v 0 := by
  have y : (∫ r in s..(0:ℝ), L.value r (Y₀.x r) + (0 : ℝ → R3) r) = ∫ _ in s..(0:ℝ), (0:R3) := by
    apply intervalIntegral.integral_congr_Ioo_of_le z
    intro t ht
    simp only [a.neg _ ht.2,Pi.zero_apply,add_zero]
  rw [←Y₀.v_equation s hs 0 (zeroOnInterval B),intervalIntegral.integral_zero] at y
  exact (sub_eq_zero.mp y).symm

lemma free_legOnInterval (a : Kick.FieldOnInterval B L) 
    (hs : s ∈ spanOnInterval B) : pathOnInterval Y₀ s = castPin s (pathOnInterval Y₀ (pin s)) := by
  rcases le_total 0 s with y|y
  · simp [pin,max_eq_left y,castPin,min_eq_right y,pathOnInterval]
  have j : (∫ r in s..(0:ℝ), Y₀.v r) = (∫ _ in s..(0:ℝ), Y₀.v 0) :=
    intervalIntegral.integral_congr (by
      intro t ht
      exact negative_vOnInterval Y₀ a (uIcc_subset_Icc hs (zeroOnInterval B) ht) (ht.2.trans (max_le y le_rfl)))
  rw [←Y₀.x_equation _ hs _ (zeroOnInterval B),intervalIntegral.integral_const,zero_sub,neg_smul] at j
  simp only [pathOnInterval,pin,castPin,max_eq_right y,min_eq_left y,negative_vOnInterval Y₀ a hs y]
  exact Prod.ext (by change Y₀.x s = _; rw [sub_eq_iff_eq_add] at j; rw [j]; abel_nf) rfl

end
end CoulombR3.Section3.VelocityTest
