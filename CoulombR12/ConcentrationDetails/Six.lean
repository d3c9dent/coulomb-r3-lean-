import CoulombR12.ConcentrationDetails.Bound

/-! The six tests on one deterministic interval. Their common tail has prefactor twelve. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ConcentrationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]
variable {S : CharacteristicSample B n Ω} {j : Fin n} {g : PhasePoint → ℝ}

abbrev Index := Fin 3 ⊕ Fin 3

def tests (B : VlasovBackground) (X V : ℝ → R3) (R : ℝ) (J : Set ℝ) :
    Index → PhasePoint → ℝ :=
  Sum.elim ![probeHit20Var B X V R J,probeAVar B X V R J,probeThirdVar B X V R J]
    (fun r z => probeFieldVar B X V R J z r)

def failure (S : CharacteristicSample B n Ω) (j : Fin n) (X V : ℝ → R3)
    (R : ℝ) (J : Set ℝ) := ⋃ r, bad S j R (tests B X V R J r)

theorem six {J : Set ℝ} (np : 1 < n) (cp : 0 < C) (rp : 0 < R)
    (h : ∀ r, Test S j R C (tests B X V R J r)) :
    MeasurableSet (failure S j X V R J) ∧
      S.P.real (failure S j X V R J) ≤
        12 * Real.exp (-(cost C*(n:ℝ)*R^2*probeH n/probeLog n)) := by
  have := S.hP
  refine ⟨MeasurableSet.iUnion fun r => ((h r).tail np cp rp).1,?_⟩
  unfold failure
  refine ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum (fun r _ => ((h r).tail np cp rp).2))).trans_eq ?_
  simp [Index,Fintype.card_sum]
  ring

end
end CoulombR12.ConcentrationDetails
