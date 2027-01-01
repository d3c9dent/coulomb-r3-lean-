import CoulombR12.Initial.Region

/-! Symmetric marked-pair kernel. Both endpoints carry the same
eligibility test. The slow cap dominates the reciprocal scale away
from the position diagonal. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}

theorem flip_speed (N : ℝ) (x z : PhasePoint) : speed N x z = speed N z x := by
  unfold speed gap
  rw [norm_sub_rev x.1,norm_sub_rev x.2]

theorem flip_mark (B : VlasovBackground) (N ψ : ℝ) (x z : PhasePoint) :
    mark B N ψ x z ↔ mark B N ψ z x := by
  simp only [mark,visit,gap,flip_speed N x z,norm_sub_rev x.1 z.1,norm_sub_rev x.2 z.2,
    norm_sub_rev (B.Φ _ x).1 (B.Φ _ z).1]

def ticket (F : FlowData a T) (N ψ : ℝ) (J : Set PhasePoint) : Set Pair :=
  {w | w.1 ∈ J ∧ w.2 ∈ J ∧ mark (background F) N ψ w.1 w.2}

theorem ticket_meas (F : FlowData a T) (N ψ : ℝ) (m : MeasurableSet J) :
    MeasurableSet (ticket F N ψ J) :=
  (measurable_fst m).inter ((measurable_snd m).inter (marked_meas F N ψ))

def charge (N ψ : ℝ) (w : Pair) : ℝ≥0∞ :=
  if speed N w.1 w.2 ≤ cutoff N ψ then ENNReal.ofReal (N^(1/3:ℝ))
  else reciprocal N w.2 w.1

theorem charge_meas (N ψ : ℝ) : Measurable (charge N ψ) :=
  Measurable.ite (slow_meas N (cutoff N ψ)) measurable_const (speed_meas N).inv.ennreal_ofReal

theorem charge_one (l : 1 ≤ N) (ψ : ℝ) (w : Pair) : 1 ≤ charge N ψ w := by
  unfold charge
  split
  · exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow l (by norm_num))
  · rename_i a
    have q := (cutoff_pos (zero_lt_one.trans_le l) ψ).trans (lt_of_not_ge a)
    exact ENNReal.one_le_ofReal.mpr ((one_le_inv₀ q).mpr (min_le_left ..))

theorem charge_bound (l : 1 ≤ N) (ψ : ℝ) (d : x.1 ≠ z.1) :
    reciprocal N z x ≤ charge N ψ (x,z) := by
  unfold charge
  split
  · have q : N^(-(1/3:ℝ)) ≤ speed N x z :=
      Start.floor_scale l (norm_sub_pos_iff.mpr d) (norm_nonneg _)
    have np := zero_lt_one.trans_le l
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_div,Real.rpow_neg np.le,inv_inv] using
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos np _) q
  · exact le_rfl

def ticketFee (F : FlowData a T) (N ψ : ℝ) (J : Set PhasePoint) :=
  (ticket F N ψ J).indicator (charge N ψ)

theorem ticketFee_meas (F : FlowData a T) (N ψ : ℝ) (m : MeasurableSet J) :
    Measurable (ticketFee F N ψ J) := (charge_meas ..).indicator (ticket_meas F _ _ m)

theorem ticketFee_even (F : FlowData a T) (N ψ : ℝ) (J : Set PhasePoint)
    (x z : PhasePoint) : ticketFee F N ψ J (x,z) = ticketFee F N ψ J (z,x) := by
  have t : (x,z) ∈ ticket F N ψ J ↔ (z,x) ∈ ticket F N ψ J := by
    simp only [ticket,mem_ofPred_eq,flip_mark _ _ _ x z,and_left_comm]
  simp only [ticketFee,indicator,t,charge,reciprocal,flip_speed N x z]
end
end CoulombR12.Initial
