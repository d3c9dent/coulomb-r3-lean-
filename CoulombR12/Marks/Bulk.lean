import CoulombR12.Marks.Scale

/-! The bulk hypotheses and the two individual off-pair primitives. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
open Individual
variable {d : ℝ}

def weight (e : LocalEdge P) (T Tbar A : ℝ) := (e.omega T Tbar A).real univ

def low (e : LocalEdge P) (T Tbar A d : ℝ) :=
  ∀ f : LocalEdge P, e.Adj f → weight f T Tbar A ≤ P.N^d

def constant (B : VlasovBackground) (β : ℝ) :=
  1 + 2 * (bulkK0 β : ℝ) * bulkTraceConst B β

theorem const_pos (B : VlasovBackground) (β : ℝ) : 0 < constant B β := by
  unfold constant
  positivity [bulkTraceConst_pos B β]

structure Data (B : VlasovBackground) {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B n Ω) (w : Ω) (s : ℝ) (P : GroupSystem n)
    (β γ A C Tbar : ℝ) : Prop where
  physical : IsPhysicalSystem B S w s P
  ap : 0 < A
  bp : 0 < Tbar
  bu : Tbar ≤ 1
  cn : 0 ≤ C
  bulk : let G := bulkStrongGraph P B.T A β
    (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
    (∀ U, IsUnionOfOneOrTwoStrongComponents G U →
       FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
    (∀ i U, IsBulkAdmissible G (bulkK0 β) i U → ∀ t ∈ Icc 0 s,
       ‖bulkRemainderIntegral B P i U t‖ ≤
         C * probeLog n * Real.sqrt (probeH n) * bulkRho n γ t)

namespace Data
variable (H : Data B S w s P β γ A C Tbar)
include H

theorem ht : P.t₁ ≤ B.T := H.physical.2.2.2.1.le.trans H.physical.2.1
theorem hu : P.t₁ ≤ 1 := H.ht.trans B.hT_le_one
theorem hn : 0 ≤ P.t₁ := H.physical.1.trans_eq H.physical.2.2.2.1.symm

theorem retained (n₃ : 3 ≤ n) (i : Fin n) (U : Finset (Fin n))
    (ad : IsBulkAdmissible (bulkStrongGraph P B.T A β) (bulkK0 β) i U)
    (t : ℝ) (ht : t ∈ Icc 0 s) :
    ‖bulkRemainderIntegral B P i U t‖ ≤ error C γ n := by
  have ht1 := ht.2.trans (H.physical.2.1.trans B.hT_le_one)
  have hh := probeH_pos (show 1 < n by omega)
  refine (H.bulk.2.2 i U ad t ht).trans ?_
  dsimp only [error,bulkRho]
  have l := (probeLog_pos (show 1 < n by omega)).le
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht1 hh.le))
      (Real.rpow_nonneg (by positivity) _)) (by positivity [H.cn])

theorem signal_bound (m : Margin A C γ d P.N n) (e : LocalEdge P) (o : low e B.T Tbar A d) :
    signal B e P.t₁ ≤ constant B β * raw P.N d := by
  have hk := bulkTraceConst_pos B β
  have h := Individual.both H.physical m.nat H.ap H.bp H.bulk.1 H.bulk.2.1
    (H.retained m.nat) e o
  exact h.trans ((add_le_add m.rem
    (mul_le_mul_of_nonneg_left (m.small le_rfl H.ap) (by positivity))).trans_eq
    (by unfold constant; ring))

theorem trace (n₃ : 3 ≤ n) (e : LocalEdge P) :
    P.N^(-(1/3:ℝ)) ≤ e.initialScale ∧
      Mixed.Inputs.Amount e B A (bulkTraceConst B β) := by
  have g {t : ℝ} := localPair_trace_of_bulk H.physical n₃ H.ap H.bulk.2.1 e.property.2.2 (t := t)
  exact ⟨(g (left_mem_Icc.mpr H.hn)).1,(g (right_mem_Icc.mpr H.hn)).2⟩

theorem impulse (m : Margin A C γ d P.N n) (e : LocalEdge P)
    (w : e.initialScale * weight e B.T Tbar A ≤ P.N^d) :
    (∫ t in Icc 0 P.t₁, rate P e.left e.right t) ≤
      bulkTraceConst B β * wide P.N d e.initialScale := by
  have h := H.trace m.nat e
  have c := Repeat.regular e H.physical.2.2.1 le_rfl
  rw [weight,LocalEdge.omega,P.pulseWeightMeasure_real_univ e.left e.right
    H.physical.2.2.1 e.property.2 c.pos B.hT H.bp H.ap m.three H.ht] at w
  exact (Repeat.impulse_le e H.physical.2.2.1 le_rfl).trans (h.2.trans
    (mul_le_mul_of_nonneg_left (m.trace w H.ap ((Real.rpow_pos_of_pos P.hN _).trans_le h.1))
      (bulkTraceConst_pos B β).le))

end Data
end Passages.Marks
end
end CoulombR12
