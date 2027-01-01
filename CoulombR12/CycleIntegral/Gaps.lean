import CoulombR12.CycleSpeed.Two

/-! Two distinct large gaps by telescoping the signed differences around the circuit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}
variable {Z : V → Motion} {p q J : V → ℝ} {G E : Set (V → ℝ)} {k : V}
  {Y M x₀ y₀ : ℝ}
variable {x : V → ℝ} {e g b₁ b₂ b₃ b₄ : V} {U W₁ Q : ℝ}

def count (V : Type) [Fintype V] := (Fintype.card V:ℝ)

lemma card (c : Circuit V) : 3 ≤ count V := by
  unfold count
  exact_mod_cast c.size

lemma pair (c : Circuit V) (t : V → ℝ) (i : V) (dp : 0 < D)
    (h : count V*D ≤ Lag.gap c t i) : ∃ j, j ≠ i ∧ D ≤ Lag.gap c t j := by
  let g := fun j => t (c.after j) - t j
  have e : ∑ j, g j = 0 := by
    rw [show g = fun j => t (c.pred.symm j) - t j from rfl,Finset.sum_sub_distrib,
      Equiv.sum_comp c.pred.symm t,sub_self]
  let U := Finset.univ.erase i
  have a : g i = -∑ j ∈ U, g j := eq_neg_of_add_eq_zero_left
    ((Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans e)
  by_contra! no
  have l : Lag.gap c t i ≤ ∑ _ ∈ U, D := by
    change |g i| ≤ _
    rw [a,abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
      (no j (Finset.mem_erase.mp hj).1).le)
  rw [Finset.sum_const,nsmul_eq_mul,show U.card = Fintype.card V-1 from
    (Finset.card_erase_of_mem (Finset.mem_univ i)).trans (congrArg (· - 1) Finset.card_univ),
    Nat.cast_sub (by have := c.size;omega),Nat.cast_one] at l
  unfold count at h
  linarith

lemma big_pair (c : Circuit V) (t : V → ℝ) (dp : 0 < D)
    (h : ∃ i j, count V^2*D ≤ |t i-t j|) :
    ∃ i j, j ≠ i ∧ D ≤ Lag.gap c t i ∧ D ≤ Lag.gap c t j := by
  obtain ⟨i,e⟩ := Lag.separated c h
  change count V^2*D ≤ count V * Lag.gap c t i at e
  rw [pow_two,mul_assoc] at e
  have b := le_of_mul_le_mul_left e (by linarith [card c])
  obtain ⟨j,ne,r⟩ := pair c t i dp b
  exact ⟨i,j,ne,(le_mul_of_one_le_left dp.le (by linarith [card c])).trans b,r⟩

end
end CoulombR12.CycleIntegral
