import CoulombR12.PathDetails.Directory

/-! Measurability and the ordered disjoint tuple estimate on independent labels. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

open ProbabilityTheory

theorem disjoint_tuples
    (C4 : ℝ) (m : ℕ) (hm : 6*(C4+2)/η < m) {Ω I A E : Type*} [MeasurableSpace Ω] [DecidableEq I] [Fintype A] [Fintype E]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ} (hN : 1 ≤ N)
    (hcard : (Fintype.card E : ℝ) ≤ N ^ (C4 : ℝ))
    {sample : I → Ω → CoulombR3.Section1.PhasePoint}
    (hind : iIndepFun sample P) (hmeas : ∀ i, Measurable (sample i))
    (labels : A → Finset I) (test : ∀ _ : E, ∀ a, Set (labels a → CoulombR3.Section1.PhasePoint))
    (htest : ∀ e a, MeasurableSet (test e a))
    (hpath : ∀ e, (∑ a, P.real ((fun ω (i : labels a) => sample i.1 ω) ⁻¹' test e a)) ≤
      N ^ (-η / 6)) :
    let bad : Set Ω := {ω | ∃ (e : E) (t : Fin m → A),
      Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) ∧
      ∀ i, (fun j : labels (t i) => sample j.1 ω) ∈ test e (t i)}
    let count := fun (e : E) ω => ∑ t : Fin m → A,
      (if Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) then
        ⋂ i, (fun ω (j : labels (t i)) => sample j.1 ω) ⁻¹' test e (t i)
        else (∅ : Set Ω)).indicator (fun _ => (1:ℝ)) ω
    MeasurableSet bad ∧
    (∀ e, ∫ ω, count e ω ∂P ≤ N ^ (-(m:ℝ)*η/6)) ∧
    P.real bad ≤ N ^ C4 * N ^ (-(m:ℝ)*η/6) ∧
    N ^ C4 * N ^ (-(m:ℝ)*η/6) ≤ N ^ (-(2:ℝ)) := by
  classical
  dsimp only
  let event := fun e a => (fun ω (i : labels a) => sample i.1 ω) ⁻¹' test e a
  let tupleEvent := fun (e : E) (t : Fin m → A) =>
    if Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) then ⋂ i, event e (t i) else ∅
  let count := fun e ω => ∑ t, (tupleEvent e t).indicator (fun _ => (1 : ℝ)) ω
  have htuple (e : E) (t : Fin m → A) : MeasurableSet (tupleEvent e t) := by
    dsimp [tupleEvent]
    split
    · exact MeasurableSet.iInter fun i => (htest e (t i)).preimage
        (Measurable.of_eval fun j => hmeas j.1)
    · exact MeasurableSet.empty
  have hUnion :
      {ω | ∃ (e : E) (t : Fin m → A),
        Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) ∧
        ∀ i, (fun j : labels (t i) => sample j.1 ω) ∈ test e (t i)} =
      ⋃ e, ⋃ t, tupleEvent e t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    apply exists₂_congr
    intro e t
    by_cases ht : Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b)))
    · simp [tupleEvent, ht, event, Set.mem_iInter]
    · simp [tupleEvent, ht]
  refine ⟨hUnion ▸ ?_, ?_⟩
  · exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion (htuple e)
  have hb (e : E) := fan_disjoint_tuple_expectation hind hmeas labels (test e) (htest e) m
  have hbad :=
    directory C4 m hm hN hcard count (fun e => (hb e).1) (fun e => (hb e).2.1)
      (fun e => (hb e).2.2.1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
        (hpath e) _))
  refine ⟨hbad.1, ?_, hbad.2.2⟩
  convert hbad.2.1 using 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun e => ((hb e).2.2.2 ω).symm

end
end CoulombR12.PathDetails
