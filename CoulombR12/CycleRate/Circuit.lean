import CoulombR12.CycleRate.Power

/-! Combine short and long intervals using one finite coefficient for all permitted circuit sizes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion CycleTrim
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleIntegral (amount mult cut inflate toll localFee)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d U S : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}

theorem core (h : Input F C δ R Q η K n) (w : Circuit V)
    (f : ∀ i, Fits n Q (p i) (q i)) :
    CycleSum.bill w K (CycleIntegral.orbits F (fun _ => 0)) p q (zone F C δ p q) ≤
      ENNReal.ofReal (coin C R Q (Fintype.card V)) * ENNReal.ofReal ((n:ℝ)^η / δ) := by
  have pl : CycleIntegral.Plan a T C δ K p q (zone F C δ p q) :=
    ⟨h.cp,h.dp,fun i => (f i).pos,fun i => (f i).vel,h.m,zone_m,
      fun _ l => l.1.1,fun _ l => l.1.2.1⟩
  have lo : ∀ t ∈ zone F C δ p q, ∃ i j, δ ≤ |t i - t j| := fun _ l => l.1.2.2
  have cap : ∀ i, q i ≤ Q := fun i => (f i).cap
  have v := fee_upper h w
  rw [← ENNReal.ofReal_mul' (div_nonneg (zero_le_one.trans h.nn) h.dp.le)]
  by_cases s : short F C δ
  · exact (CycleIntegral.lag F w (fun _ => 0) pl h.rp h.vol h.qp cap lo s).trans
      (ENNReal.ofReal_le_ofReal (coin_upper h w v.2))
  have data : CycleIntegral.Data F C δ R Q 3 η K p q (zone F C δ p q) n :=
    ⟨pl,h.rp,h.vol,fun i => (f i).high,fun i => (f i).low,h.paid,fun _ l => l.2.resolve_left s⟩
  exact (CycleIntegral.cycle w data h.qp cap lo).trans
    (ENNReal.ofReal_le_ofReal (coin_upper h w v.1))

def bound (a T C R Q : ℝ) (k : ℕ) :=
  (∑ i ∈ Finset.range (k+1), ENNReal.ofReal (coin C R Q i)) *
    (∑ i ∈ Finset.range (k+1), CycleTrim.expense a T Q i)

lemma finite (a T C R Q : ℝ) (k : ℕ) : bound a T C R Q k ≠ ⊤ := by
  have : volume (Icc (-a) T) ≠ ⊤ := measure_Icc_lt_top.ne
  have sm (f : ℕ → ℝ≥0∞) (m : ∀ i, f i ≠ ⊤) (j : ℕ) :
      ∑ i ∈ Finset.range j, f i ≠ ⊤ := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ]; exact ENNReal.add_ne_top.mpr ⟨ih,m j⟩
  exact ENNReal.mul_ne_top (sm _ (fun _ => ENNReal.ofReal_ne_top) _)
    (sm (CycleTrim.expense a T Q) (fun _ => ENNReal.mul_ne_top
      (ENNReal.pow_ne_top this) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) _)

lemma uniform (c : Loop V) (ct : Fintype.card V ≤ k) (x : ℝ≥0∞) :
    ENNReal.ofReal (coin C R Q (Fintype.card c.rim)) * x * CycleTrim.expense a T Q c.rem ≤
      bound a T C R Q k * x := by
  have i : Fintype.card c.rim ≤ k :=
    (Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun i => i ∈ c.rim))).trans ct
  have j : c.rem ≤ k :=
    (Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun i => i ∉ c.rim))).trans ct
  rw [mul_right_comm]
  exact mul_le_mul' (mul_le_mul'
    (Finset.single_le_sum (f:=fun i => ENNReal.ofReal (coin C R Q i)) (fun _ _ => bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le i)))
    (Finset.single_le_sum (f:=CycleTrim.expense a T Q) (fun _ _ => bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le j)))) le_rfl

end
end CoulombR12.CycleRate
