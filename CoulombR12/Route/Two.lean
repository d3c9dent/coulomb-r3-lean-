import CoulombR12.Branch.Theorem

/-! Exact conditional pair integration at two distinct vertices of an arbitrary finite path, retaining every other marginal. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [DecidableEq V] {i j v w x y z o : V}
    {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)] {M c : ℝ≥0∞}
    {E : Set (V → RoughPin)} {p q : V → RoughPin}

def rest (ν : V → Measure RoughPin) (i j x : V) :=
  if x = i ∨ x = j then Measure.dirac (0 : RoughPin) else ν x

instance finite_rest (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)] (i j x : V) :
    IsFiniteMeasure (rest ν i j x) := by
  unfold rest
  split <;> infer_instance

def replace (i j : V) (p : V → RoughPin) (t : RoughPin × RoughPin) (x : V) :=
  if x = i then t.1 else if x = j then t.2 else p x

@[simp] theorem left (i j : V) (p : V → RoughPin) (t : RoughPin × RoughPin) :
    replace i j p t i = t.1 := by simp [replace]

theorem right (e : i ≠ j) (p : V → RoughPin) (t : RoughPin × RoughPin) :
    replace i j p t j = t.2 := by simp [replace,e.symm]

theorem other (f : x ≠ i) (g : x ≠ j) (p : V → RoughPin) (t : RoughPin × RoughPin) :
    replace i j p t x = p x := by simp [replace,f,g]

theorem measurable_replace (i j : V) :
    Measurable (fun z : (V → RoughPin) × RoughPin × RoughPin => replace i j z.1 z.2) := by
  apply Measurable.of_eval
  intro x
  by_cases e : x = i
  · subst x; simp only [left]; exact measurable_snd.fst
  by_cases f : x = j
  · simp only [replace,ite_eq_right e,ite_eq_left f]; exact measurable_snd.snd
  simp only [other e f]
  exact (measurable_pi_apply x).comp measurable_fst

theorem rectangle (e : i ≠ j) (S : V → Set RoughPin) :
    (fun z : (V → RoughPin) × RoughPin × RoughPin => replace i j z.1 z.2) ⁻¹' univ.pi S =
      (univ.pi (fun x => if x=i ∨ x=j then univ else S x)) ×ˢ (S i ×ˢ S j) := by
  ext ⟨p,t⟩
  simp only [mem_preimage,mem_univ_pi,mem_prod]
  constructor
  · intro h
    refine ⟨?_,by simpa only [left] using h i,by simpa only [right e] using h j⟩
    intro x; split
    · trivial
    next a => simpa only [other (not_or.mp a).1 (not_or.mp a).2] using h x
  rintro ⟨h,a,b⟩ x
  by_cases f : x = i
  · subst x; rwa [left]
  by_cases g : x = j
  · subst x; rwa [right e]
  rw [other f g]
  simpa [f,g] using h x


end
end CoulombR12.Route
