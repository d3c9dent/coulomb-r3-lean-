import CoulombR12.Initial.Rectangle

/-! The ordinary gap exception on one dyadic speed shell. -/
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
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}


def dyad (q : ℝ) (j : ℕ) := 2^j * q

theorem shell (hp : 0 < p) (low : p ≤ Q) :
    ∃ k : ℕ, dyad p k ≤ Q ∧ Q < 2*dyad p k := by
  obtain ⟨k,a,b⟩ := exists_nat_pow_near ((one_le_div hp).mpr low) (by norm_num : (1:ℝ)<2)
  rw [pow_succ] at b
  exact ⟨k,(le_div_iff₀ hp).mp a,((div_lt_iff₀ hp).mp b).trans_eq (by unfold dyad; ring)⟩

theorem potential (n : 0 < N) (q : 0 < Q) (a : Q ≤ speed N x z)
    (g : gap x z < speed N x z/2) :
    ‖x.1-z.1‖ ≤ 4/(N*Q^2) := by
  let y := ‖x.1-z.1‖
  have r : 0 ≤ y := norm_nonneg _
  by_cases h : y = 0
  · exact h.le.trans (by positivity)
  have t : 0 < y := lt_of_le_of_ne r (Ne.symm h)
  have m : speed N x z ≤ gap x z + (Real.sqrt (N*y))⁻¹ := min_le_right ..
  have l : Q/2 ≤ (Real.sqrt (N*y))⁻¹ := by linarith
  have k := pow_le_pow_left₀ (half_pos q).le l 2
  rw [inv_pow,Real.sq_sqrt (by positivity)] at k
  change y ≤ _
  field_simp at k ⊢
  nlinarith only [k]

def exc (N ψ : ℝ) := {z : Pair | ¬valid N ψ z.1 z.2}

theorem exc_meas (N ψ : ℝ) : MeasurableSet (exc N ψ) := by
  have f : Measurable (fun z : Pair => speed N z.1 z.2) := by unfold speed gap; fun_prop
  have g : Measurable (fun z : Pair => gap z.1 z.2) := by unfold gap; fun_prop
  simp only [exc,valid,not_imp,not_le]
  exact (measurableSet_lt measurable_const f).inter (measurableSet_lt g (f.div_const _))

theorem covers (n : 0 < N) (ψ : ℝ) (x : PhasePoint) :
    Prod.mk x ⁻¹' exc N ψ ⊆ ⋃ j : ℕ, rectangle x
      (4/(N*dyad (cutoff N ψ) j^2)) (dyad (cutoff N ψ) j) := by
  intro z g
  have i := not_imp.mp (show ¬valid N ψ x z from g)
  have p : 0 < cutoff N ψ := Real.rpow_pos_of_pos n _
  obtain ⟨j,a,b⟩ := shell p i.1.le
  have m : 0 < dyad (cutoff N ψ) j := by unfold dyad; positivity
  have k := not_le.mp i.2
  refine mem_iUnion.mpr ⟨j,mem_rectangle.mpr ⟨potential n m a k,?_⟩⟩
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (show gap x z ≤ _ by linarith)

theorem per_shell (B : IntervalBackground) (n : 0 < N) (p : 0 < Q)
    (x : PhasePoint) (j : ℕ) :
    (law B).real (rectangle x (4/(N*dyad Q j^2)) (dyad Q j)) ≤
      (64*toll B/(N^3*Q^3)) * (1/8:ℝ)^j := by
  have q : 0 < dyad Q j := by unfold dyad; positivity
  refine (cost B x (by positivity) q.le).trans_eq ?_
  unfold dyad
  rw [div_pow,div_pow,one_pow]
  rw [show (8:ℝ)^j = ((2:ℝ)^j)^3 by rw [←pow_mul,mul_comm,pow_mul]; norm_num]
  field_simp
  ring

end
end CoulombR12.Initial
