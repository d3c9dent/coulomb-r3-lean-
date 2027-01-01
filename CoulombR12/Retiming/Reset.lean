import CoulombR12.Retiming.Transport

/-! Root integration for sigma-finite products, with raw measured translations of arbitrary size. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type} [Fintype V] [DecidableEq V] {a T C : ℝ} {n : ℕ}
    {b : Frame V a T} {U : Frame.Pulses b C n}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

variable (r : Equivalent U A (Schedule.direct M) p q)
    {Q : Finset (Sym2 V)} {L R : ℝ} {Z : Set PhasePoint}

open Passages
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open Returns (Weights Threshold)
open Passages.Angles (Calibration)
variable {F : FlowData a T} {w₀ : Coordinates.Range} {u₀ : Graph.Settings}
    {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {x₀ : CoulombR3.Section4.Marginal.Free n} {σ : V → Fin n}
    {W : Weights} {s₀ : Threshold W (Initial.law F.extended)}
    {cal : Calibration F.base} {Λ : Finset ℝ} {K K₀ K₁ D₀ d₁ c r₀ : ℝ}
    {m M₀ r₁ k : ℕ} {μ : V → Measure R3} {E : Set (V → RoughPin)}
    {J J₀ : SimpleGraph V} {u₁ : PhasePoint} {Q₀ : Finset (Sym2 V)}
    {anchor : (V → RoughPin) → Icc (-a) T}
    {Z₀ : Set ((V → RoughPin) × PhasePoint)}
variable (clean₀ : avoid b M s(x,y))

variable {E' : Set (V → RoughPin)} {Z₁ : Set ((V → RoughPin) × PhasePoint)}
    {mode : Option Bool} {tag : Sym2 V → Bool} {H₁ H₂ H₃ H₄ : ℝ}


open Short (toZero toAnchor fiber invert)
theorem anchor_change (U : Frame.Pulses b C n) (ν : V → Measure RoughPin)
    [∀ i, SigmaFinite (ν i)] (ma : Measurable anchor) :
    MeasurePreserving
      (fun a : (V → RoughPin) × PhasePoint => (a.1,toAnchor U anchor a.1 a.2))
      ((Measure.pi ν).prod volume) ((Measure.pi ν).prod volume) := by
  refine (MeasurePreserving.id (Measure.pi ν)).skew_product (g:=toAnchor U anchor)
    ?_ (Eventually.of_forall fun p => ?_)
  · have h := (roughIncident_inputs b.G b.tree b.root U.H U.F U.int U.meas).2.1 b.root
    have j : Measurable fun x : ((V → RoughPin) × PhasePoint) × ℝ =>
        (U.forces x.1.1).force b.root x.2 := h.comp (measurable_fst.fst.prodMk measurable_snd)
    exact b.B.pulse_flow_measurable
      (g:=fun x : (V → RoughPin) × PhasePoint => (U.forces x.1).force b.root)
      j (fun x => (U.forces x.1).integrable b.root) measurable_const
      (measurable_subtypeVal.comp (ma.comp measurable_fst))
      (fun _ => b.reg.origin) (fun x => (anchor x.1).property) measurable_snd
  exact (b.B.flow_measurePreserving b.reg.origin (anchor p).property
    ((U.forces p).integrable b.root) b.reg.sym).map_eq

variable [∀ i, SigmaFinite (ν i)]

lemma integrate (ma : Measurable anchor) (mE : MeasurableSet Z₀)
    (mb : MeasurableSet Z)
    (region : ∀ p z, (p,z) ∈ Z₀ → toZero U anchor p z ∈ Z)
    {P₀ : ℝ≥0∞} (h : ∀ z ∈ Z, MeasurableSet (fiber U anchor Z₀ z) →
      Measure.pi ν (fiber U anchor Z₀ z) ≤ P₀) :
    ((Measure.pi ν).prod volume) Z₀ ≤ volume Z * P₀ := by
  let g := fun a : (V → RoughPin) × PhasePoint => (a.1,toAnchor U anchor a.1 a.2)
  have mp := anchor_change U ν ma
  have me : MeasurableSet (g ⁻¹' Z₀) := mp.measurable mE
  rw [←mp.measure_preimage mE.nullMeasurableSet,Measure.prod_apply_symm me]
  calc
    _ ≤ ∫⁻ z, Z.indicator (fun _ => P₀) z ∂volume := by
      apply lintegral_mono
      intro z
      change Measure.pi ν (fiber U anchor Z₀ z) ≤ _
      by_cases t : z ∈ Z
      · rw [indicator_of_mem t]
        exact h z t (measurable_prodMk_right me)
      have r : fiber U anchor Z₀ z = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p u => t ?_
        have e := region p (toAnchor U anchor p z) u
        rwa [invert] at e
      rw [r,measure_empty]; exact bot_le
    _ = _ := by rw [lintegral_indicator mb,setLIntegral_const,mul_comm]

end
end CoulombR12.Retiming
