import CoulombR12.PermutationDetails.Ordered

/-! Use the explicit consecutive pairs (2i,2i+1). Any unpaired last label is unused. Prove the conditional identity and the full product law at fixed shuffle. -/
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

def slots (n : ℕ) : Partition n 2 (n/2) where
  toFun a := ⟨2*a.1.val+a.2.val,by omega⟩
  inj' := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    have eq := congrArg Fin.val h
    dsimp only at eq
    have u : i = j := by omega
    have v : k = l := by omega
    rw [u,v]

def schedule (σ : Shuffles n) : Partition n 2 (n/2) :=
  (slots n).trans σ.toEmbedding

def pair : Edge 2 := (0,1)
def cost : State 2 → ℝ := link pair

/-- Average over successive disjoint pairs of the shuffled labels. -/
def observed (x : State n) (σ : Shuffles n) :=
  mean cost (group (schedule σ) x)

lemma distinct (a : Fin (n/2)) : slots n (a,0) ≠ slots n (a,1) :=
  (slots n).injective.ne (by simp)

lemma cost_eq (x : State n) (σ : Shuffles n) (a : Fin (n/2)) :
    cost (group (schedule σ) x a) =
      readPair x (slots n (a,0)) (slots n (a,1)) σ := rfl

theorem conditional (hn : 2 ≤ n) (x : State n) :
    avg (observed x) = 2*n*pot x/((n:ℝ)-1) := by
  have p : 0 < ((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n/2)
  let f := fun a : Fin (n/2) => readPair x (slots n (a,0)) (slots n (a,1))
  have h : avg (observed x) = avg (fun σ => ∑ a, f a σ)/((n/2:ℕ):ℝ) := by
    change ((∑ σ, (∑ a, f a σ)/((n/2:ℕ):ℝ))/(Fintype.card (Shuffles n):ℝ)) = _
    rw [← Finset.sum_div,div_right_comm]
    rfl
  have v (a : Fin (n/2)) : avg (f a) = 2*n*pot x/((n:ℝ)-1) := price x (distinct a)
  rw [h,sum f]
  simp_rw [v]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ p.ne']

/-- Before conditioning on the sample, for each fixed shuffle the full
ordered list of pairs has product law. Hence the uniform mixture has the same law. -/
theorem law (B : IntervalBackground) (σ : Shuffles n) :
    MeasurePreserving (group (schedule σ)) (samples B (Fin n))
      (copies (samples B (Fin 2)) (n/2)) := by
  have : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  exact group_preserve _ (schedule σ)

end
end CoulombR12.PermutationDetails
