import CoulombR3.Section2.RoughOutVelocity

/-! The time triangle for the velocity tail, in both time orders. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClampedFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b t s A D L : ℝ} {field : ℝ → R3 → R3} {force : ℝ → R3}

def triangle (b : ℝ) : Set (ℝ × ℝ) := {p | p.2 ∈ uIcc p.1 b}

lemma measurable_triangle (b : ℝ) : MeasurableSet (triangle b) := by
  exact (measurableSet_le (measurable_fst.min measurable_const) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.max measurable_const))

lemma row (e : t ∈ uIcc a b) :
    uIcc a b ∩ {s | (t,s) ∈ triangle b} = uIcc t b :=
  Set.inter_eq_self_of_subset_right (uIcc_subset_uIcc e right_mem_uIcc)

lemma column (e : s ∈ uIcc a b) :
    uIcc a b ∩ {t | (t,s) ∈ triangle b} = uIcc a s := by
  ext t
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at e ⊢
    rw [uIcc_of_le e.1]
    constructor
    · rintro ⟨k,j⟩
      change s ∈ uIcc t b at j
      rw [uIcc_of_le k.2] at j
      exact ⟨k.1,j.1⟩
    intro p
    have q := p.2.trans e.2
    refine ⟨⟨p.1,q⟩,?_⟩
    change s ∈ uIcc t b
    rw [uIcc_of_le q]
    exact ⟨p.2,e.2⟩
  rw [uIcc_of_ge h] at e ⊢
  rw [uIcc_of_ge e.2]
  constructor
  · rintro ⟨k,j⟩
    change s ∈ uIcc t b at j
    rw [uIcc_of_ge k.1] at j
    exact ⟨j.2,k.2⟩
  intro p
  have q := e.1.trans p.1
  refine ⟨⟨q,p.2⟩,?_⟩
  change s ∈ uIcc t b
  rw [uIcc_of_ge q]
  exact ⟨e.1,p.1⟩

end
end CoulombR12.ClampedFlight
