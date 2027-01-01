import CoulombR12.CycleCompact.Gross
import CoulombR12.CycleRate.Tree

/-! The circuit integral restricted to a pair of close dates, including negative times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleClose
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
open CycleRate (Input Fits window window_m zone zone_m short coin fee_upper coin_upper bound uniform)
open CycleCompact (near near_m)
open CycleIntegral (count)
variable {s : ℝ}

def sectionTimes (F : FlowData a T) (C δ s : ℝ) (p q : V → ℝ) :=
  zone F C δ p q ∩ {t | near (C*(s^3*δ)) t}

lemma section_m : MeasurableSet (sectionTimes F C δ s p q) :=
  zone_m.inter (near_m _ _)

def range (c : Loop V) (u : V) (F : FlowData a T) (C δ b d s : ℝ) :=
  window c u F C δ b d ∩ skim c.rim ⁻¹' {t | near (C*(s^3*δ)) t}

lemma range_m : MeasurableSet (range c u F C δ b d s) :=
  window_m.inter ((near_m _ _).preimage (skim_m _))

theorem core (h : Input F C δ R Q η K n) (w : Circuit V)
    (f : ∀ i, Fits n Q (p i) (q i)) (ct : 4 ≤ Fintype.card V)
    (ps : 0 < s) (ss : s ≤ 1) :
    CycleSum.bill w K (CycleIntegral.orbits F (fun _ => 0)) p q (sectionTimes F C δ s p q) ≤
      ENNReal.ofReal (coin C R Q (Fintype.card V)) * ENNReal.ofReal ((n:ℝ)^η / δ) *
        ENNReal.ofReal (count V^2*s) := by
  have pl : CycleIntegral.Plan a T C δ K p q (sectionTimes F C δ s p q) :=
    ⟨h.cp,h.dp,fun i => (f i).pos,fun i => (f i).vel,h.m,section_m,
      fun _ t => t.1.1.1,fun _ t => t.1.1.2.1⟩
  have lo : ∀ t ∈ sectionTimes F C δ s p q, ∃ i j, δ ≤ |t i-t j| := fun _ t => t.1.1.2.2
  have cap : ∀ i, q i ≤ Q := fun i => (f i).cap
  have f₀ : ∀ t ∈ sectionTimes F C δ s p q, near (C*(s^3*δ)) t := fun _ t => t.2
  have v := fee_upper h w
  rw [← ENNReal.ofReal_mul' (div_nonneg (zero_le_one.trans h.nn) h.dp.le)]
  by_cases e : short F C δ
  · exact (CycleCompact.lag F w (fun _ => 0) pl h.rp h.vol h.qp cap lo e ct ps ss f₀).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (coin_upper h w v.2)) le_rfl)
  have data : CycleIntegral.Data F C δ R Q 3 η K p q (sectionTimes F C δ s p q) n :=
    ⟨pl,h.rp,h.vol,fun i => (f i).high,fun i => (f i).low,h.paid,fun _ t => t.1.2.resolve_left e⟩
  exact (CycleCompact.cycle w data h.qp cap lo ct ps ss f₀).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (coin_upper h w v.1)) le_rfl)

end
end CoulombR12.CycleClose
