import CoulombR12.ArmDetails.Ordering

/-! The clipped ordered counts and both row bounds for the physical weights. The maximizer is chosen once, for all rows. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ArmDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option linter.unusedSectionVars false
variable {α : Type u} [DecidableEq α] {n k m K : ℕ}
    {B : VlasovBackground} {β A C : ℝ}
    {Ω : Type v} [MeasurableSpace Ω]

variable {s : ℝ} {S : CharacteristicSample B n Ω} {ω : Ω} {P : GroupSystem n}

def total (w : Fin n → Fin n → ℝ) (i : Fin n) (σ : Finset (Arm n)) :=
  ∑ z ∈ σ, min 1 (Arm.weight w i z)

theorem arms (p : IsPhysicalSystem B S ω s P) (ap : 0 < A) (np : 3 ≤ n)
    (lp : 2 ≤ probeLog n) (cp : 0 ≤ C)
    (h : bulkArmCondition P B.T A ⌊probeLog n⌋₊ C)
    (i : Fin n) (σ : Finset (Arm n)) (a : IsArmFamily i σ) :
    let m := ⌊probeLog n⌋₊
    let U := total (bulkWeight P B.T A) i σ
    max (U-(m:ℝ)) 0 ^ m ≤ (m.factorial:ℝ)*(n:ℝ)^C ∧
      U ≤ (m:ℝ)*(1+(n:ℝ)^(C/(m:ℝ))) ∧
      (m:ℝ)*(1+(n:ℝ)^(C/(m:ℝ))) ≤ (1+Real.exp (2*C))*probeLog n ∧
      U ≤ Real.exp (2*C)*probeLog n := by
  intro m U
  let w := bulkWeight P B.T A
  have u := bulkWeight_nonneg_of_physical B S ω s P p ap np
  have e : P.N = n := p.2.2.2.2.1
  have z : armSum w i m ≤ (n:ℝ)^C := by rw [←e]; exact h i
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have mp : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have g := armFamily_sum_bound w u i m mp _ (Real.rpow_nonneg nn.le C) z σ a
  have q := floor_log_mul_rpow_bound (by omega : 1 < n) lp C cp
  have r : ((n:ℝ)^C)^(1/(m:ℝ)) = (n:ℝ)^(C/(m:ℝ)) := by
    rw [←Real.rpow_mul nn.le,mul_one_div]
  change (m:ℝ) * ((n:ℝ)^C)^(1/(m:ℝ)) ≤ _ at q
  refine ⟨?_,?_,?_,g.trans q⟩
  · exact (ordering σ (fun z => min 1 (Arm.weight w i z)) (fun t ht =>
      le_min zero_le_one (armWeight_nonneg w u i t (a.1 t ht))) (fun _ _ => min_le_left ..)
      m).trans (mul_le_mul_of_nonneg_left ((elementary_le w u i σ a m).trans z) (by positivity))
  · rw [←r]
    exact g.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [←r,mul_add,mul_one,add_mul,one_mul]
  exact add_le_add (Nat.floor_le (by linarith)) q

theorem rows (p : IsPhysicalSystem B S ω s P) (ap : 0 < A) (np : 3 ≤ n)
    (lp : 2 ≤ probeLog n) (bp : 0 < β) (cp : 0 ≤ C)
    (tree : bulkTreeCondition P B.T A (bulkK0 β))
    (h : bulkArmCondition P B.T A ⌊probeLog n⌋₊ C) :
    let w := bulkWeight P B.T A
    let cap := Real.exp (2*C)*probeLog n
    (∀ i, ∑ j ∈ Finset.univ.erase i, min 1 (w i j) ≤ cap) ∧
    ∃ f : Fin n → Fin n, (∀ j, f j ≠ j) ∧ (∀ j l, l ≠ j → w j l ≤ w j (f j)) ∧
      ∀ i, ∑ j ∈ Finset.univ.filter (fun j =>
        j ≠ i ∧ (n:ℝ)^β < w j (f j) ∧ f j ≠ i),
        min 1 (w i j * w j (f j)) ≤ (bulkK0 β:ℝ)*cap := by
  intro w cap
  have e : P.N = n := p.2.2.2.2.1
  have u := bulkWeight_nonneg_of_physical B S ω s P p ap np
  obtain ⟨f,l,q⟩ := exists_offDiag_maximizer (by omega : 2 ≤ n) w
  refine ⟨fun i => bulkRowSum_bound P B.T A C cp e lp i h u,f,l,q,?_⟩
  intro i
  rw [←e]
  exact bulkTwoEdgeRowSum_bound P B.T A β C cp e lp bp i f l q tree h u

end
end CoulombR12.ArmDetails
