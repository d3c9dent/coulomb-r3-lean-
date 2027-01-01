import CoulombR12.MarkCharges.Block
import CoulombR12.MarkMeasures.Block

/-! The block projection bound holds even for a nonmeasurable phase set by a measurable hull. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.MarkCharges
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Orbit Passages Returns Measured
open Passages.Angles (Calibration)
open Initial (ud lag)
variable {n : ℕ} {a σ u Q P R M D C K v : ℝ} {F : FlowData a σ}
    {A : Graph.Settings} {J : Set PhasePoint} {z : PhasePoint}
    {w : Coordinates.Range} {cal : Calibration F.base}
set_option synthInstance.maxSize 8192

open Coordinates.Range (Branch)
open TreeVolume (Ed)
variable {H : Full n} {q : Branch H} {e : Ed q} {L : Volume.Shell q} {S : Set (Sym2 (Fin n))} {η : ℝ}

theorem cylinder (hn : 0 < (n:ℝ)) (p : Volume.paired q e)
    (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings) (η : ℝ)
    (L : Volume.Shell q) (S : Set (Sym2 (Fin n))) (U : Set PhasePoint) :
    Volume.laws w cal A η L S e (Prod.snd ⁻¹' U) ≤
      ENNReal.ofReal ((n:ℝ)^(1+Graph.inflation F.base A.ψ)/L.speed e) * volume U := by
  let V := toMeasurable volume U
  have m : MeasurableSet V := measurableSet_toMeasurable ..
  have h : MeasurableSet ((Prod.snd : RoughPin → PhasePoint) ⁻¹' V) := m.preimage measurable_snd
  apply (measure_mono (Set.preimage_mono (f:=Prod.snd)
    (show U ⊆ V from subset_toMeasurable volume U))).trans
  rw [← lintegral_indicator_one h, MarkMeasures.block hn p w cal A η L S (measurable_one.indicator h)]
  apply mul_le_mul_right
  have k : volume V = volume U := measure_toMeasurable U
  rw [← k, ← lintegral_indicator_one m]
  apply le_trans (setLIntegral_le_lintegral _ _)
  exact le_of_eq (lintegral_congr (fun x => by
    by_cases hx : x ∈ V <;> simp [hx]))

end
end CoulombR12.MarkCharges
