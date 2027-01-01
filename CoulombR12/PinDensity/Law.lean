import CoulombR12.PinDensity.Point

/-! Volume domination for a kept independent pin on any admitting set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (out start pre free scale rate)
open Passages Passages.Angles
variable {a T N Q p R C M u r s η c A : ℝ}
    {w : Coordinates.Range} {B : VlasovBackground} {cal : Calibration B}
    {n : ℕ} {x : RoughPin}

open Coordinates.Range (Branch)
open TreeVolume (Ed infR spanR boundsR)
open Volume (tagged paired laws)
variable {H : Full n} {q : Branch H} {L : Volume.Shell q} {j : Ed q} {v : ℝ}
    {J : Set (Sym2 (Fin n))} {G : Graph.Settings}
    {Y : Set (PhasePoint × RoughPin)} {b : ℝ≥0∞}

lemma dominated {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} {U : Set X} (m : Measurable f) (h : ∀ x ∈ U, f x ≤ b) :
    μ.withDensity f U ≤ b * μ U := by
  let V := toMeasurable μ U ∩ {x | f x ≤ b}
  have e : MeasurableSet V :=
    (measurableSet_toMeasurable ..).inter (measurableSet_le m measurable_const)
  have r : U ⊆ V := fun _ i => ⟨subset_toMeasurable _ _ i,h _ i⟩
  apply (measure_mono r).trans
  rw [withDensity_apply _ e]
  apply le_trans (b:=∫⁻ _ in V, b ∂μ)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem e] with x a
    exact a.2
  rw [setLIntegral_const]
  exact mul_le_mul_right ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable ..)) _

lemma ordinary (w : Coordinates.Range) (cal : Calibration B) (nn : 3 ≤ (n:ℝ))
    (hs : infR B w.β / n ≤ 1) (hp : 0 < p) (qp : 0 < Q) (cp : 0 < C)
    (f : j.val ∈ q.order.forest.edgeSet) (out : ¬paired q j)
    (h : ∀ y ∈ Y, p/2 ≤ ‖(pre y.2).2.1‖ ∧ Q/C ≤ scale n (pre y.2).2) :
    (volume.prod (laws w cal G v L J j)) Y ≤
      (if tagged J q j then ENNReal.ofReal (Volume.separateFactor cal G n (L.height j)) else 1) *
        (TreeVolume.factor n G.A *
          ENNReal.ofReal (8*C*growth G.Tbar B.T (infR B w.β) (spanR B w.β) *
            Real.log n ^ 2 / (p^3*Q))) * volume Y := by
  unfold laws Volume.law
  rw [prod_withDensity_right (Volume.tariff_meas ..),Volume.clock,ite_eq_right out,
    ←Measure.volume_eq_prod,←Measure.volume_eq_prod]
  apply dominated ((Volume.tariff_meas ..).comp measurable_snd)
  intro y i
  have k := point (A:=G.A) nn (boundsR B w.β).2 (boundsR B w.β).1 B.hT
    G.tp hs hp qp cp (h y i).1 (h y i).2
  have nf : ¬TreeVolume.lost q j := fun z => z f
  simp only [Function.comp_apply,Volume.tariff,out,↓reduceIte,Volume.ordinary,nf]
  by_cases g : tagged J q j
  · simp only [g,↓reduceIte]
    exact mul_le_mul_right k _
  simp only [g,↓reduceIte,one_mul]
  exact k

end
end CoulombR12.PinDensity
