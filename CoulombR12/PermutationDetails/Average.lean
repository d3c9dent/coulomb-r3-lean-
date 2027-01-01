import CoulombR12.LimitDetails.Initial
import CoulombR3.Section4.MarginalIndependence

/-! Conditional averages over the finite uniform law on permutations. All ordered pairs of distinct labels have the same marginal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PermutationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles CoulombR3.Section3
open CoulombR3.Section4.Energy (pe pot link Edge same diag link_m link_nn)
open CoulombR3.Section4.Matching (mean)
open CoulombR3.Section4.Averages (copies mean_second mean_l2 mean_integral)
open CoulombR3.Section4.Marginal (group block Partition group_preserve)
open ProbabilityTheory
variable {n m : ℕ} {x : State n} {i j l k : Fin n} {B : IntervalBackground} {p C : ℝ}
set_option linter.unusedSectionVars false

/-- Expectation over the uniform permutation conditional on a fixed sample. -/
abbrev Shuffles (n : ℕ) := Equiv.Perm (Fin n)

def avg (f : Shuffles n → ℝ) := (∑ σ, f σ)/(Fintype.card (Shuffles n))

lemma size_pos (n : ℕ) : 0 < (Fintype.card (Shuffles n):ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma constant (n : ℕ) (c : ℝ) : avg (fun _ : Shuffles n => c) = c := by
  have h := size_pos n
  rw [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

lemma sum {I : Type} [Fintype I] (f : I → Shuffles n → ℝ) :
    avg (fun σ => ∑ a, f a σ) = ∑ a, avg (f a) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

lemma permute (f : Shuffles n → ℝ) (τ : Shuffles n) :
    avg (fun σ => f (τ.trans σ)) = avg f := by
  have t : (∑ σ : Shuffles n, f (τ.trans σ)) = ∑ σ, f σ :=
    Equiv.sum_comp (Equiv.mulRight τ) f
  rw [avg,t]
  rfl

def readPair (x : State n) (i j : Fin n) (σ : Shuffles n) :=
  pe (x (σ i)) (x (σ j))

lemma equal (x : State n) (d : i ≠ j) (e : l ≠ k) :
    avg (readPair x i j) = avg (readPair x l k) := by
  let u : Bool → Fin n := fun b => if b then i else j
  let v : Bool → Fin n := fun b => if b then l else k
  have a : Injective u := by
    intro p q h
    cases p <;> cases q <;> simp_all [u,Ne.symm d]
  have b : Injective v := by
    intro p q h
    cases p <;> cases q <;> simp_all [v,Ne.symm e]
  obtain ⟨τ,h⟩ := Equiv.Perm.exists_extending_pair _ _ a b
  have s : τ i = l := h true
  have t : τ j = k := h false
  rw [←permute (readPair x i j) τ]
  simp only [readPair,Equiv.trans_apply,s,t]
  rfl

end
end CoulombR12.PermutationDetails
