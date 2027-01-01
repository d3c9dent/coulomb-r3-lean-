import CoulombR12.Branch.Powers

/-! R12 Section 5, Part I. A single branch with two ordinary pins and at most one fixed intervening jump. The endpoint map may include any additional frozen flights and translations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Branch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a b T s t x₀ C M A q N R D r δ η p c d : ℝ} {B : RoughSpatialField} {P : Density T}
    {Q : Set PhasePoint} {x v w z : R3}

    {k : RoughActualCut B (-a) T} {S : Set PhasePoint} {E : Set (ℝ × PhasePoint)}
    {K c₀ : ℝ≥0∞}

variable {U : Set (RoughPin × RoughPin)} {m n : Measure R3}

def Admits (B : RoughSpatialField) (a T D R p : ℝ) (U : Set (RoughPin × RoughPin)) : Prop :=
  (∀ e ∈ U, e.1.1 ∈ Icc (-a) T ∧ e.2.1 ∈ Icc (-a) T ∧ ‖e.1.2.2‖ ≤ R) ∧
  ∀ x : PhasePoint, ∀ s ∈ Icc (-a) T, ∃ k : RoughActualCut B (-a) T,
    ∀ t (ht : t ∈ Icc (-a) T), ∃ F : End T D,
      ∀ z : PhasePoint, make x s (t,z) ∈ U → k.cut ht z ∈ F.ok p

theorem reference (reg : Tree.Regular B a T) (j : 0 < R) (dn : 0 ≤ D)
    (g : Small B a T R K) (pp : 0 < p) (pu : p ≤ 1)
    [IsProbabilityMeasure m] [IsProbabilityMeasure n] (u : MeasurableSet U)
    (h : Admits B a T D R p U) :
    ((FreePin.ref a T R m).prod (FreePin.ref a T R n)) U ≤
      rise B a T D R K * ENNReal.ofReal (p^(0.01:ℝ)) * elapsed a T := by
  refine slices j u (fun e he => (h.1 e he).1) ?_
  intro x s hs
  obtain ⟨k,hk⟩ := h.2 x s hs
  have m₁ : Measurable (make x s) := by unfold make; fun_prop
  exact power (k:=k) reg j g (u.preimage m₁)
    (fun z hz => (h.1 (make x s z) hz).2) dn pp pu hk

theorem same_branch (reg : Tree.Regular B a T) (j : 0 < R) (dn : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ m n : Measure R3,
      IsProbabilityMeasure m → IsProbabilityMeasure n → ∀ U, MeasurableSet U →
      Admits B a T D R p U →
      ((FreePin.ref a T R m).prod (FreePin.ref a T R n)) U ≤
        ENNReal.ofReal (C * p^(0.01:ℝ)) := by
  obtain ⟨K,fin,g⟩ := small reg j
  let c := rise B a T D R K * elapsed a T
  have f : c < ⊤ := ENNReal.mul_lt_top (rise_fin _ _ _ _ _ fin) ENNReal.ofReal_lt_top
  refine ⟨c.toReal+1,by positivity,?_⟩
  intro p pp pu m n im jn U mu h
  refine (reference (m:=m) (n:=n) reg j dn g pp pu mu h).trans ?_
  rw [mul_right_comm,ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' ?_ le_rfl
  change c ≤ _
  exact (ENNReal.ofReal_toReal f.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))


end
end CoulombR12.Branch
