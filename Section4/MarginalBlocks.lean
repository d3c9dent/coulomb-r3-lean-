import CoulombR3.Section4.MarginalLikelihood
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}

open ProbabilityTheory
variable {M N : Measure (State n)} {H : Set X}

def select {I : Type} (e : I → Fin n) (x : Fin n → X) : I → X := fun i => x (e i)
lemma select_m {I : Type} (e : I → Fin n) : Measurable (select (X:=X) e) :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

lemma select_preserve {I : Type} [Fintype I] (μ : Measure X) [IsProbabilityMeasure μ]
    {e : I → Fin n} (i : Injective e) :
    MeasurePreserving (select e) (copies μ n) (Measure.pi fun _ => μ) := by
  have h := (iIndepFun_pi (μ:=fun _ : Fin n => μ) (X:=fun _ => id)
    (fun _ => measurable_id.aemeasurable)).precomp i
  refine ⟨select_m _,(h.map_fun_eq_pi_map (fun j => (measurable_pi_apply (e j)).aemeasurable)).trans ?_⟩
  exact congrArg Measure.pi (funext fun j =>
    (measurePreserving_eval (fun _ : Fin n => μ) (e j)).map_eq)

def first (h : k ≤ n) := select (X:=PhasePoint) (Fin.castLE h)
def marginal (h : k ≤ n) (M : Measure (State n)) := M.map (first h)
lemma first_m (h : k ≤ n) : Measurable (first h) := select_m _
lemma marginal_prob (h : k ≤ n) [IsProbabilityMeasure M] :
    IsProbabilityMeasure (marginal h M) :=
  (Measure.isProbabilityMeasure_map_iff (first_m h).aemeasurable).mpr inferInstance

lemma copies_first (ρ : Measure PhasePoint) [IsProbabilityMeasure ρ] (h : k ≤ n) :
    marginal h (copies ρ n) = copies ρ k :=
  (select_preserve ρ (Fin.castLEEmb h).injective).map_eq

lemma Exchangeable.select_law (h : Exchangeable M) (kn : k ≤ n)
    {e : Fin k → Fin n} (i : Injective e) : MeasurePreserving (select e) M (marginal kn M) := by
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair _ _ (Fin.castLEEmb kn).injective i
  have a : select (X:=PhasePoint) e = first kn ∘ relabel p := by
    funext x j
    exact congrArg x (hp j).symm
  refine ⟨select_m _,?_⟩
  rw [a,←Measure.map_map (first_m kn) (relabel_m p),(h p).map_eq]
  rfl

abbrev Partition (n k m : ℕ) := (Fin m × Fin k) ↪ Fin n

def partition (n k : ℕ) : Partition n k (n/k) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact Nat.div_mul_le_self n k))

def block (e : Partition n k m) (j : Fin m) : State n → State k :=
  select fun i => e (j,i)

lemma block_m (e : Partition n k m) (j : Fin m) : Measurable (block e j) := select_m _
lemma block_preserve (h : Exchangeable M) (kn : k ≤ n) (e : Partition n k m) (j : Fin m) :
    MeasurePreserving (block e j) M (marginal kn M) :=
  h.select_law kn (fun _ _ v => congrArg Prod.snd (e.injective v))

lemma block_count (kp : 0 < k) (kn : k ≤ n) :
    (n:ℝ) ≤ 2*k*(↑(n/k:ℕ):ℝ) := by
  have h := Nat.lt_mul_div_succ n kp
  have v := Nat.div_pos kn kp
  have l : n ≤ 2*k*(n/k) := by
    nlinarith [Nat.mul_le_mul_left k v]
  exact_mod_cast l

end
end CoulombR3.Section4.Marginal
