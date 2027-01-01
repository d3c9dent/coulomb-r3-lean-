import CoulombR12.Fan.Scales
import CoulombR3.Section2.FanBootstrap

/-! Disjoint label sets and the polynomial directory union. Adapted from ATG FanBootstrap, with the saving η. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000

open ProbabilityTheory

def copies (C4 : ℕ) := 1000000000000000000*(C4+2)+1
def bound (C4 : ℕ) := m₀ + copies C4 + 2

theorem power (C4 : ℕ) (N : ℝ) (hN : 1 ≤ N) :
    N ^ (C4:ℝ) * (N ^ (-η)) ^ copies C4 ≤ N ^ (-(2 : ℝ)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
  refine Real.rpow_le_rpow_of_exponent_le hN ?_
  norm_num [η,copies]
  linarith

theorem many_tuples (C4 : ℕ)
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ} (hN : 1 ≤ N)
    (hcard : (Fintype.card ι : ℝ) ≤ N ^ (C4 : ℝ))
    (tupleCount : ι → Ω → ℝ)
    (hnn : ∀ i ω, 0 ≤ tupleCount i ω)
    (hint : ∀ i, Integrable (tupleCount i) P)
    (hE : ∀ i, ∫ ω, tupleCount i ω ∂P ≤ (N ^ (-η)) ^ copies C4) :
    P.real {ω | ∃ i : ι, 1 ≤ tupleCount i ω} ≤ N ^ (-(2 : ℝ)) := by
  have t (i : ι) : P.real {ω | 1 ≤ tupleCount i ω} ≤ (N ^ (-η)) ^ copies C4 := by
    simpa using (mul_meas_ge_le_integral_of_nonneg (ae_of_all P (hnn i)) (hint i) (1:ℝ)).trans (hE i)
  rw [show {ω | ∃ i : ι, 1 ≤ tupleCount i ω} = ⋃ i, {ω | 1 ≤ tupleCount i ω}
    by ext; simp]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun i _ => t i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg (Real.rpow_nonneg
    (zero_le_one.trans hN) _) _)).trans (power C4 N hN)

theorem tuples
    (C4 : ℕ) {Ω I A E : Type*} [MeasurableSpace Ω] [DecidableEq I] [Fintype A] [Fintype E]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ} (hN : 1 ≤ N)
    (hcard : (Fintype.card E : ℝ) ≤ N ^ (C4 : ℝ))
    {sample : I → Ω → CoulombR3.Section1.PhasePoint}
    (hind : iIndepFun sample P) (hmeas : ∀ i, Measurable (sample i))
    (labels : A → Finset I) (test : ∀ _ : E, ∀ a, Set (labels a → CoulombR3.Section1.PhasePoint))
    (htest : ∀ e a, MeasurableSet (test e a))
    (hpath : ∀ e, (∑ a, P.real ((fun ω (i : labels a) => sample i.1 ω) ⁻¹' test e a)) ≤
      N ^ (-η)) :
    let bad : Set Ω := {ω | ∃ (e : E) (t : Fin (copies C4) → A),
      Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) ∧
      ∀ i, (fun j : labels (t i) => sample j.1 ω) ∈ test e (t i)}
    MeasurableSet bad ∧ P.real bad ≤ N ^ (-(2 : ℝ)) := by
  classical
  dsimp only
  let event := fun e a => (fun ω (i : labels a) => sample i.1 ω) ⁻¹' test e a
  let tupleEvent := fun (e : E) (t : Fin (copies C4) → A) =>
    if Pairwise (fun a b => Disjoint (labels (t a)) (labels (t b))) then ⋂ i, event e (t i) else ∅
  let count := fun e ω => ∑ t, (tupleEvent e t).indicator (fun _ => (1 : ℝ)) ω
  have htuple (e : E) (t : Fin (copies C4) → A) : MeasurableSet (tupleEvent e t) := by
    dsimp [tupleEvent]
    split
    · exact MeasurableSet.iInter fun i => (htest e (t i)).preimage
        (Measurable.of_eval fun j => hmeas j.1)
    · exact MeasurableSet.empty
  have hUnion :
      {ω | ∃ (e : E) (t : Fin (copies C4) → A),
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
  have hb (e : E) := fan_disjoint_tuple_expectation hind hmeas labels (test e) (htest e) (copies C4)
  have hbad :=
    many_tuples C4 hN hcard count (fun e => (hb e).1) (fun e => (hb e).2.1)
      (fun e => (hb e).2.2.1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
        (hpath e) _))
  convert hbad using 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun e => ((hb e).2.2.2 ω).symm

end
end CoulombR12.Fan
