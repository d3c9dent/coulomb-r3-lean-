import CoulombR3.Section4.AveragesTensor
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Averages
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open ProbabilityTheory Matching Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {g : X → ℝ}


variable [IsProbabilityMeasure μ]

def insert (n : ℕ) (X : Type) [MeasurableSpace X] :
    X × (Fin n → X) ≃ᵐ (Fin (n+1) → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm

lemma insert_zero (x : X) (y : Fin n → X) : insert n X (x,y) 0 = x := by
  simp [insert,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

lemma insert_succ (x : X) (y : Fin n → X) (i : Fin n) :
    insert n X (x,y) i.succ = y i := by
  simp [insert,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

lemma insert_law (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (insert n X) (μ.prod (copies μ n)) (copies μ (n+1)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm

/-- Tensorization by revealing one coordinate at a time. -/
theorem differences {f : (Fin n → X) → ℝ} (m : Measurable f) (b : ∀ z, |f z| ≤ C)
    (w : ∀ (i : Fin n) (x y : Fin n → X), (∀ j, j ≠ i → x j = y j) → f x - f y ≤ d) :
    variance f (copies μ n) ≤ n*d^2 := by
  induction n with
  | zero =>
    have h : f = fun _ => f Fin.elim0 := funext fun x => congrArg f (Subsingleton.elim ..)
    rw [h,variance_eq_integral measurable_const.aemeasurable]
    simp
  | succ n ih =>
    let e := insert n X
    have a : Measurable (f ∘ e) := m.comp e.measurable
    have l := insert_law μ n
    have v : variance f (copies μ (n+1)) =
        variance (f ∘ e) (μ.prod (copies μ n)) := by
      rw [←l.map_eq,variance_map m.aemeasurable l.measurable.aemeasurable]
    rw [v,Nat.cast_succ,add_mul,one_mul]
    apply tensor a (fun _ => b _)
    · intro x
      refine ih (a.comp measurable_prodMk_left) (fun _ => b _) ?_
      intro i y z h
      refine w i.succ _ _ ?_
      refine Fin.cases (by simp [e,insert_zero]) ?_
      intro j hj
      rw [show e (x,y) j.succ = _ from insert_succ ..,
        show e (x,z) j.succ = _ from insert_succ ..]
      exact h j fun eq => hj (congrArg Fin.succ eq)
    intro x x' y
    refine w 0 _ _ ?_
    exact Fin.cases (by simp) (fun j _ => (insert_succ x y j).trans (insert_succ x' y j).symm)

end
end CoulombR3.Section4.Averages
