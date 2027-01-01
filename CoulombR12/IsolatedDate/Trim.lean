import CoulombR12.IsolatedDate.Borel

/-! The single-visit bound keeps the second initial phase in the occupied set and integrates the isolated relative phase exactly. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : ℝ}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}
open Returns (Threshold Weights Buffered returnCondition)
open Returns.Chart (Dates Twin)
open ShortPath (integral ratio propagated coefficient)
variable {α β γ ξ η δ κ σ A N R W₁ : ℝ} {K : Set PhasePoint}
  {f : ℝ → ℝ≥0∞} {W : Weights} {μ : Measure PhasePoint} {S₀ : Threshold W μ}
  {z₀ : Twin} {e : Dates} {Δ : V → ℝ}

open OccupiedCycle (separated both)
open CycleFunds (volumeCap volume_bound)

lemma trim (F : FlowData a T) (mk : MeasurableSet K)
    {E : Set Dates} (me : MeasurableSet E)
    (s : separated a T d M r Q (L+A) (q+A) ⊆ E) (H : ℝ) :
    (∫⁻ w, ticket F K M d r Q L q A H w) =
      ∫⁻ e in E, ∫⁻ z, ticket F K M d r Q L q A H (e,z) := by
  rw [Measure.volume_eq_prod,lintegral_prod _ (ticket_m F mk ..).aemeasurable,
    ←lintegral_indicator me]
  refine lintegral_congr fun e => ?_
  by_cases h : e ∈ E
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h]
  have u (z : Twin) : (e,z) ∉ hits F K M d r Q L q A := fun y => h (s y.1)
  simp only [ticket,indicator_of_notMem (u _),lintegral_zero]

lemma area (F : FlowData a T) : volume (CycleLong.dates a T) ≤ ENNReal.ofReal 4 := by
  rw [CycleLong.dates,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    ←ENNReal.ofReal_mul (by linarith [F.ha,F.haT])]
  exact ENNReal.ofReal_le_ofReal ((mul_self_le_mul_self (by linarith [F.ha,F.haT])
    (show T- -a ≤ 2 by linarith [F.haT,F.hT])).trans_eq (by norm_num))

lemma relative_mp (F : FlowData a T) (s : ℝ) :
    MeasurePreserving (fun z : Twin => ((launch F s z).1,z.2)) volume volume := by
  have a := (CycleMotion.forward F 0 s).1
  have j : MeasurePreserving (fun z : Twin => (z.1,z.2-coast F s z.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure PhasePoint)).skew_product
      (g:=fun y x => x-coast F s y)
      (measurable_snd.sub (a.measurable.comp measurable_fst))
      (Eventually.of_forall fun y => (shift_mp _).map_eq)
  exact Measure.measurePreserving_swap.comp
    (j.comp (Measure.measurePreserving_swap.comp (a.prod (MeasurePreserving.id volume))))

lemma mass_slice (F : FlowData a T) (mk : MeasurableSet K) (e : Dates)
    (M d r Q L q A H : ℝ) :
    (∫⁻ z, ticket F K M d r Q L q A H (e,z)) ≤
      ENNReal.ofReal ((r^3*Q)⁻¹*(H/L^3)) * (volume (box (M*r) (M*Q)) * volume K) := by
  let B := box (M*r) (M*Q) ×ˢ K
  let f := B.indicator (fun _ => ENNReal.ofReal ((r^3*Q)⁻¹*(H/L^3)))
  have mb : MeasurableSet B := box_m.prod mk
  have mf : Measurable f := measurable_const.indicator mb
  refine le_trans ?_ (((relative_mp F e.1).lintegral_comp mf).trans_le ?_)
  · apply lintegral_mono
    intro z
    dsimp only [f]
    by_cases h : (e,z) ∈ hits F K M d r Q L q A
    · have k : ((launch F e.1 z).1,z.2) ∈ B := ⟨h.2.2.1,h.2.1.2⟩
      rw [ticket,indicator_of_mem h,indicator_of_mem k]
    rw [ticket,indicator_of_notMem h]
    exact bot_le
  unfold f
  rw [lintegral_indicator mb,setLIntegral_const]
  unfold B
  rw [Measure.volume_eq_prod,Measure.prod_prod]

end
end CoulombR12.IsolatedDate
