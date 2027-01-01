import CoulombR12.InitialMarks.Rows

/-! The adjacent leaf can be another marked edge or a physical heavy edge. Keep the common parent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialMarks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial Passages.Marks
variable {n k : ℕ} {a T b C D N A R Q c L ψ η p : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {x z : PhasePoint} {K K' J : Set PhasePoint}
  {S : Threshold W (law F.extended)}
set_option synthInstance.maxSize 8192

def markKernel (F : FlowData a T) (N ψ : ℝ) (m : MeasurableSet J)
    (r : ∀ z, (law F.extended).real (edge F N ψ J z) ≤ row F N ψ) :
    Leaves.Kernel (law F.extended) where
  f := (ticket F N ψ J).indicator fun _ => 1
  even x z := by
    have e : (x,z) ∈ ticket F N ψ J ↔ (z,x) ∈ ticket F N ψ J := by
      simp only [ticket,mem_ofPred_eq,flip_mark _ _ _ x z,and_left_comm]
    simp only [indicator,e]
  meas := measurable_const.indicator (ticket_meas F N ψ m)
  price := ENNReal.ofReal (row F N ψ)
  one z := by
    have q : MeasurableSet (edge F N ψ J z) :=
      (measurable_id.prodMk measurable_const) (ticket_meas F N ψ m)
    have eq : (fun y => (ticket F N ψ J).indicator (fun _ => (1:ℝ≥0∞)) (y,z)) =
        (edge F N ψ J z).indicator (fun _ => 1) := rfl
    rw [eq,lintegral_indicator q,lintegral_const,Measure.restrict_apply_univ,one_mul]
    exact (ofReal_measureReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (r z))

def sibling (F : FlowData a T) (n : ℕ) (m : MeasurableSet J)
    (r : ∀ z, (law F.extended).real (edge F n ψ J z) ≤ row F n ψ)
    (hn : 3 ≤ (n:ℝ)) (ha : 0 < A) (hp : 0 < p) (ht : 2*p < 3) :=
  (markKernel F n ψ m r).sum (ordinaryKernel F.extended
    (InitialDetails.kernel (original F.extended) hn ha hp ht Start.heavy))

theorem subset (F : FlowData a T) (n : ℕ) (m : MeasurableSet J)
    (r : ∀ z, (law F.extended).real (edge F n ψ J z) ≤ row F n ψ)
    (hn : 3 ≤ (n:ℝ)) (ha : 0 < A) (hp : 0 < p) (ht : 2*p < 3) :
    {y : State n | (∀ i, y i ∈ J) ∧ ¬lone F ψ A y} ⊆
      crowded (ticket F n ψ J) (sibling F n m r hn ha hp ht).f n := by
  rintro y ⟨v,q⟩
  unfold lone at q
  push Not at q
  obtain ⟨i,j,k,d,g,f,w,s⟩ := q
  refine ⟨i,j,k,d,g,f,⟨v j,v i,(flip_mark ..).mp w⟩,?_⟩
  change 1 ≤ (ticket F n ψ J).indicator (fun _ => (1:ℝ≥0∞)) (y k,y i) +
    Start.alert (original F.extended) n A Start.heavy y i k
  by_cases tag : mark (background F) n ψ (y i) (y k)
  · rw [indicator_of_mem (show (y k,y i) ∈ ticket F n ψ J from
      ⟨v k,v i,(flip_mark ..).mp tag⟩)]
    exact le_self_add
  rw [Start.alert_one (by linarith : 1 < (n:ℝ)) (s tag)]
  exact le_add_self

end
end CoulombR12.InitialMarks
