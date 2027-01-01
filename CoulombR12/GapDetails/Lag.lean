import CoulombR12.GapDetails.Span

/-! Short-span integral exactly on the max-minus-min domain, with no speed floor or preimage restriction. The endpoint n=3 is included. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.GapDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleTrace CycleBox Returns
open CycleIntegral (orbits)
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j k : V}
    {a T C R D d h r u l b : ℝ} {K : Set PhasePoint}
    {F : FlowData a T} {Z : V → Motion} {p q J t : V → ℝ} {G : Set (V → ℝ)}
    {z : V → PhasePoint}

def amount (C R : ℝ) (n : ℕ) :=
  max 0 ((C^7)^n * CycleRate.coin C (CycleFunds.volumeCap R) (C^2) n)

theorem lag [Nonempty V] (F : FlowData a T) (c : Circuit V) (A : V → Force T)
    (dp : 0 < D) (du : D ≤ 1) (short : C*D ≤ Local.localTime F.toDensity.M)
    (m : MeasurableSet K) (v : K ⊆ closedBall (0:PhasePoint) R)
    (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i)
    (l : ∀ i, p i ≤ C*q i) (u : ∀ i, q i ≤ C) :
    let I := OccupiedCycle.integral c K (orbits F A) C p q (dates a T C D)
    let n := Fintype.card V
    I ≤ ENNReal.ofReal (amount C R n * D^((n:ℤ)-4)) ∧
    I ≤ ENNReal.ofReal (amount C R n / D) := by
  intro I n
  have cn : 0 ≤ amount C R n := le_max_left ..
  have k : I ≤ ENNReal.ofReal (amount C R n * D^((n:ℤ)-4)) := by
    rcases le_or_gt 1 C with cp|cp
    · have h : OccupiedCycle.DatesOf a T C D p q (dates a T C D) :=
        ⟨⟨cp,pp,qp,l,u⟩,dp,measurable,fun _ mem => (membership.mp mem).1,
          fun _ mem => (membership.mp mem).2.2⟩
      refine (OccupiedCycle.lag F c A h m v (fun _ mem => (membership.mp mem).2.1) short).trans ?_
      rw [OccupiedCycle.form,Real.one_rpow,mul_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    have empty : dates (V:=V) a T C D = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun t h => (mul_lt_of_lt_one_left dp cp).not_ge (h.2.1.trans h.2.2)
    simp [I,OccupiedCycle.integral,empty]
  refine ⟨k,k.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have z : 3 ≤ n := c.size
  rw [show (n:ℤ)-4 = ((n-3:ℕ):ℤ)-1 by omega,zpow_sub₀ dp.ne',zpow_natCast,zpow_one,
    ←mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right cn (pow_le_one₀ dp.le du)) dp.le

end
end CoulombR12.GapDetails
