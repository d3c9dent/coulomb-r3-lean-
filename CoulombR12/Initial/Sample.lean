import CoulombR12.Initial.Original
import CoulombR12.Strong.Full

/-! Pair probabilities in the unconditioned product law and
the union bound over all ordered pairs of distinct labels. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open ProbabilityTheory
abbrev Pair := PhasePoint × PhasePoint

theorem pair (B : IntervalBackground) (ij : i ≠ j) :
    MeasurePreserving (fun y : State n => (y i,y j)) (samples B (Fin n)) ((law B).prod (law B)) := by
  let S := trial B n
  have := S.hP
  have h := (indepFun_iff_map_prod_eq_prod_map_map (S.hZ_meas i).aemeasurable
    (S.hZ_meas j).aemeasurable).mp (S.hZ_iIndep.indepFun ij)
  rw [S.hZ_law,S.hZ_law] at h
  exact ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),h⟩

theorem pair_cost (B : IntervalBackground) (ij : i ≠ j) {E : Set Pair} (m : MeasurableSet E) :
    (samples B (Fin n)).real {y | (y i,y j) ∈ E} = ((law B).prod (law B)).real E := by
  exact congrArg ENNReal.toReal ((pair B ij).measure_preimage m.nullMeasurableSet)

theorem union_cost (B : IntervalBackground) (h : 0 ≤ C)
    {bad : Fin n → Fin n → Set (State n)} (p : ∀ i j, i ≠ j → (samples B (Fin n)).real (bad i j) ≤ C) :
    (samples B (Fin n)).real {y | ∃ i j, i ≠ j ∧ y ∈ bad i j} ≤ (n:ℝ)^2 * C := by
  let E (i j : Fin n) := if i = j then (∅ : Set (State n)) else bad i j
  have m (i j : Fin n) : (samples B (Fin n)).real (E i j) ≤ C := by
    by_cases g : i = j
    · simpa only [E,g,ite_true,measureReal_empty] using h
    · simpa only [E,g,ite_false] using p i j g
  have sub : {y | ∃ i j, i ≠ j ∧ y ∈ bad i j} ⊆ ⋃ i, ⋃ j, E i j := by
    rintro y ⟨i,j,d,a⟩
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,by simpa only [E,d,ite_false] using a⟩⟩
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum (fun j _ => m i j)))).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def separated (y : State n) :=
  ∀ i j : Fin n, i ≠ j → (n:ℝ)^(-(5/6:ℝ)) ≤ ‖(y i).1-(y j).1‖

theorem separation (B : IntervalBackground) : High B (fun _ => separated) := by
  let V := B.toVlasovBackground
  apply High.realBound (Decay.power (pairPositionBound_nonneg V) (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let r := (n:ℝ)^(-(5/6:ℝ))
  have p : 0 ≤ r := Real.rpow_nonneg np.le _
  let E (i j : Fin n) := {y : State n | ‖(y i).1-(y j).1‖ < r}
  have l := union_cost B (bad:=E) (mul_nonneg (pairPositionBound_nonneg V) (pow_nonneg p 3))
    (fun _ _ ij => initial_position_pair_le V (trial B n) ij p)
  simp only [separated,not_forall,not_le,exists_prop]
  refine l.trans_eq ?_
  unfold r
  rw [← Real.rpow_mul_natCast np.le,mul_left_comm,← Real.rpow_natCast,
    ← Real.rpow_add np]
  norm_num

theorem separated.basic (h : separated y) (hn : 1 ≤ (n:ℝ)) :
    ∀ i j : Fin n, i ≠ j → (1:ℝ)/n ≤ ‖(y i).1-(y j).1‖ := by
  intro i j d
  rw [one_div,← Real.rpow_neg_one]
  exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)).trans (h i j d)

end
end CoulombR12.Initial
