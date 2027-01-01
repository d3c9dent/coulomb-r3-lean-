import CoulombR3.Section1.ProbeConcentration

/-! A centered deviation for an actual empirical test, using the second moment and a deterministic envelope. -/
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

def bad (S : CharacteristicSample B n Ω) (j : Fin n) (R : ℝ) (g : PhasePoint → ℝ) :=
  {ω | (n:ℝ) * R * probeH n ≤
    |(∑ l, g (S.Z l ω)) - (n:ℝ) * ∫ η, g (S.Z j η) ∂S.P|}

structure Test (S : CharacteristicSample B n Ω) (j : Fin n) (R C : ℝ)
    (g : PhasePoint → ℝ) : Prop where
  meas : Measurable g
  second : ∫ ω, g (S.Z j ω) ^ 2 ∂S.P ≤ C*probeH n*probeLog n
  bound : ∀ ω, |g (S.Z j ω)| ≤ C*probeLog n/R

def cost (C : ℝ) := 1 / (2 * (C + 2*C/3))

theorem Test.mono (h : Test S j R C g) (cd : C ≤ D) (np : 1 < n) (rp : 0 < R) :
    Test S j R D g := by
  have a := probeLog_pos np
  have b := probeH_pos np
  refine ⟨h.meas,h.second.trans ?_,fun w => (h.bound w).trans ?_⟩ <;> gcongr

theorem Test.tail (h : Test S j R C g) (np : 1 < n) (cp : 0 < C) (rp : 0 < R) :
    MeasurableSet (bad S j R g) ∧
    S.P.real (bad S j R g) ≤ 2 * Real.exp (-(cost C*(n:ℝ)*R^2*probeH n/probeLog n)) := by
  have ln := probeLog_pos np
  have hp := probeH_pos np
  have nn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt np
  constructor
  · exact measurableSet_le measurable_const
      ((Finset.measurable_sum Finset.univ fun l _ => h.meas.comp (S.hZ_meas l)).sub measurable_const).abs
  have u := probe_iid_tail_of_second_moment S h.meas j (Nat.zero_lt_of_lt np)
    (by positivity : 0 < C*probeH n*probeLog n) (by positivity : 0 ≤ C*probeLog n/R)
    h.second (Eventually.of_forall h.bound) (by positivity : 0 ≤ (n:ℝ)*R*probeH n)
  refine u.trans_eq ?_
  congr 2
  unfold cost
  field_simp

end
end CoulombR12.ConcentrationDetails
