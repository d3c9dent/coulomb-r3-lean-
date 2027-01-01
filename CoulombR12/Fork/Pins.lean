import CoulombR12.Fork.Theorem
import CoulombR12.Fork.Reorder

/-! Lift the uniform estimate to ordinary pin references with arbitrary spatial probability measures. Any measurable subset can depend on other frozen tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

variable {e : Launch × Launch} {U : Set (Launch × Launch)}


variable {m n : Measure R3} {B : Set (RoughPin × RoughPin)} {k : ℝ≥0∞}

theorem slice [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (j : 0 < R) (h : MeasurableSet B)
    (g : ∀ x y : R3, ((law T R).prod (law T R))
      {e | (pin x e.1,pin y e.2) ∈ B} ≤ k) :
    ((ref T R m).prod (ref T R n)) B ≤ k := by
  have u := insert_pair T j m n
  have := law_finite T j
  rw [←u.measure_preimage h.nullMeasurableSet]
  refine (rows (h.preimage u.measurable) MeasurableSet.univ (fun _ _ => trivial)
    (fun x _ => g x.1 x.2)).trans_eq ?_
  rw [measure_univ,mul_one]

def launch (q : RoughPin) : Launch := (q.1,q.2.2)
def visits (P : Density T) (X Y : ℝ → PhasePoint) (R p : ℝ) :=
  {z : RoughPin × RoughPin |
    (launch z.1,launch z.2) ∈ hit P X Y z.1.2.1 z.2.2.1 R p 0}

theorem pins (P : Density T) (tp : 0 < T) (dn : 0 ≤ D) (j : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃X Y⦄, Parent T D X → Parent T D Y → ∀ m n : Measure R3,
      IsProbabilityMeasure m → IsProbabilityMeasure n → ∀ p : ℝ, 0 < p → p ≤ 1 → p ≤ T →
      ∀ B, MeasurableSet B → B ⊆ visits P X Y R p →
      ((ref T R m).prod (ref T R n)) B ≤ ENNReal.ofReal (K * p^(0.01:ℝ)) := by
  obtain ⟨K,u,b⟩ := launch_fork P tp dn j
  refine ⟨K,u,?_⟩
  intro X Y f g m n i l p pp pu pt B h a
  apply slice (m:=m) (n:=n) (T:=T) (R:=R) j h
  intro x y
  refine le_trans (b:=((law T R).prod (law T R)) (hit P X Y x y R p 0)) ?_
    (b f g x y p pp pu pt)
  apply measure_mono
  intro e he
  exact @a (pin x e.1, pin y e.2) he

end
end CoulombR12.Fork
