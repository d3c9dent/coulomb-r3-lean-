import CoulombR12.Monitor.Tests

/-! Reading physical primitives at measurable dates, with a separate
argument for the actual background in the force. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}

variable {w : Targets}

open FirstEquality
open Stop (Gauge Detect Pairs asEdge fixed_pair)
variable {Q₀ : Free n → GroupSystem n} {e₀ : (x : Free n) → LocalEdge (Q₀ x)}
    {t₀ : Free n → ℝ} {ℓ : ℝ}

open TreeVolume Repeat
namespace Measured
variable {X : Type} [MeasurableSpace X] {Q : X → GroupSystem n} {τ : X → ℝ}
    {W : ExtendedBackground} {V : VlasovBackground}
variable (h : Paths W Q) (time : W.T = V.T)
include h time

lemma field (m : Measurable τ) (v : ∀ x, τ x ∈ Icc 0 (Q x).t₁) (i : Fin n) :
    Measurable fun x => V.E (τ x) ((Q x).x i (τ x)) := by
  let R := Icc (0:ℝ) V.T ×ˢ (univ : Set R3)
  have e : (fun x => V.E (τ x) ((Q x).x i (τ x))) =
      (R.piecewise (uncurry V.E) (fun _ => 0)) ∘ (fun x => (τ x,(Q x).x i (τ x))) := by
    funext x
    exact (piecewise_eq_of_mem R (uncurry V.E) (fun _ => 0) (show (τ x,(Q x).x i (τ x)) ∈ R from
      ⟨⟨(v x).1,(v x).2.trans ((h.endT x).trans_eq time)⟩,mem_univ _⟩)).symm
  rw [e]
  exact (V.hE_cont.measurable_piecewise continuousOn_const
    (measurableSet_Icc.prod MeasurableSet.univ)).comp (m.prodMk (h.pos m v i))

lemma remainder (i : Fin n) (S : Finset (Fin n))
    (m : Measurable τ) (v : ∀ x, τ x ∈ Icc 0 (Q x).t₁) :
    Measurable fun x => bulkRemainderIntegrand V (Q x) i S (τ x) := by
  refine Measurable.sub (Finset.measurable_sum _ (fun j _ => ?_)) (field (V:=V) h time m v i)
  have p : Measurable (fun x => (Q x).N) := by simp only [fun x => (h.flow x).size]; fun_prop
  exact p.inv.smul (measurable_coulombK.comp ((h.pos m v i).sub (h.pos m v j)))

lemma primitive (i : Fin n) (S : Finset (Fin n)) (m : Measurable τ)
    (v : ∀ x, τ x ∈ Icc 0 (Q x).t₁) :
    Measurable fun x => bulkRemainderIntegral V (Q x) i S (τ x) := by
  let J := {a : X × ℝ | 0 < a.2 ∧ a.2 ≤ τ a.1}
  let s := fun a : X × ℝ => clampAt 0 (Q a.1).t₁ a.2
  have ms : Measurable s := (measurable_snd.max measurable_const).min (h.stop.comp measurable_fst)
  have mj : MeasurableSet J := (measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_snd (α:=X))).inter
    (measurableSet_le measurable_snd (m.comp measurable_fst))
  let f := fun a : X × ℝ => bulkRemainderIntegrand V (Q a.1) i S (s a)
  have mf : Measurable f := remainder (V:=V) (h.along Prod.fst measurable_fst) time i S ms
    (fun _ => clamp_mem (h.nn _) _)
  have e : (fun x => bulkRemainderIntegral V (Q x) i S (τ x)) =
      fun x => ∫ u, J.indicator f (x,u) := by
    funext x
    rw [bulkRemainderIntegral,intervalIntegral.integral_of_le (v x).1,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    dsimp only
    by_cases l : u ∈ Ioc 0 (τ x)
    · have eq : s (x,u) = u := clamp_on ⟨l.1.le,l.2.trans (v x).2⟩
      rw [indicator_of_mem l,indicator_of_mem (show (x,u) ∈ J from l)]
      unfold f; rw [eq]
    rw [indicator_of_notMem l,indicator_of_notMem (show (x,u) ∉ J from l)]
  rw [e]
  exact ((mf.indicator mj).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable


end Measured

lemma maximum_read {X U : Type} [MeasurableSpace X] [TopologicalSpace U]
    [TopologicalSpace.SeparableSpace U] [Nonempty U] {g : X → U → ℝ} {a : X → ℝ}
    (c : ∀ x, Continuous (g x)) (m : ∀ z, Measurable fun x => g x z)
    (p : ∀ x, ∃ z, g x z = a x) (b : ∀ x z, g x z ≤ a x) : Measurable a := by
  apply measurable_of_Ioi
  intro u
  have eq : a ⁻¹' Ioi u = ⋃ j : ℕ, {x | u < g x (TopologicalSpace.denseSeq U j)} := by
    ext x
    simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_ofPred]
    constructor
    · intro h
      obtain ⟨z,l⟩ := p x
      exact (TopologicalSpace.denseRange_denseSeq U).exists_mem_open
        (isOpen_Ioi.preimage (c x)) ⟨z,h.trans_eq l.symm⟩
    rintro ⟨j,h⟩
    exact h.trans_le (b x _)
  rw [eq]
  exact MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (m _)

end
end CoulombR12.Monitor
