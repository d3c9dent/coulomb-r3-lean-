import CoulombR12.Fan.Prices

/-! Testing only the first two edges for a slow hit. Both orientations use the same initial law. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

def ordinary (B : IntervalBackground) (s N : ℝ) (X : ℝ → PhasePoint) :=
  {z | supported B z ∧ hits s (scale N) X (free B z)}
def slow (B : IntervalBackground) (s N : ℝ) (X : ℝ → PhasePoint) :=
  {z | supported B z ∧ ∃ t ∈ Icc 0 s, speed (scale N) (X t) (free B z t) ≤ cut N ∧
    fanHitScore (scale N) (X t) (free B z t) < 5*scale N}

lemma Prices.pos (c : Prices B R n) : 0 < (n:ℝ) := zero_lt_one.trans_le c.base
lemma Prices.root (c : Prices B R n) : Real.sqrt (scale n) ≤ cut n :=
  (square_root c.base).trans (by rw [sq]; exact mul_le_of_le_one_right (cut_pos c.pos).le (cut_le c.base))

lemma ordinary_price (g : Prices B R n) (hr : B.C0+B.Emax ≤ R)
    (hs : s ≤ B.T) (h : Track s (scale n) R X) :
    (Initial.law B).real (ordinary B s n X) ≤ largeCost n/2 := by
  refine (estimate hs hr h (scale_pos g.pos) zero_lt_one le_rfl
    (g.root.trans (cut_le g.base)) ?_).trans g.plain
  rintro z ⟨hz,t,ht,l⟩
  exact ⟨hz,t,ht,min_le_left ..,l⟩

lemma slow_price (g : Prices B R n) (hr : B.C0+B.Emax ≤ R)
    (hs : s ≤ B.T) (h : Track s (scale n) R X) :
    (Initial.law B).real (slow B s n X) ≤ smallCost n :=
  (estimate hs hr h (scale_pos g.pos) (cut_pos g.pos) (cut_le g.base) g.root
    (fun _ v => v)).trans g.slow

lemma fast (g : Prices B R n) (a : y ∈ ordinary B s n X) (w : y ∉ slow B s n X) :
    ∃ t ∈ Icc 0 s, aim X B (radius n) y t := by
  obtain ⟨z,t,ht,l⟩ := a
  have i := lt_of_not_ge (fun v => w ⟨z,t,ht,v,l⟩)
  refine ⟨t,ht,?_⟩
  unfold aim
  rw [dist_comm,dist_eq_norm]
  apply le_of_mul_le_mul_right _ (cut_pos g.pos)
  exact (mul_le_mul_of_nonneg_left i.le (norm_nonneg _)).trans (l.le.trans g.fit)

def marked (F : FlowData a T) (ψ : ℝ) (J : Set PhasePoint) (n : ℕ) (z : PhasePoint) :=
  {w | (w,z) ∈ Initial.ticket F n ψ J}

theorem mark_price (g : Prices F.extended R n) {ψ : ℝ} (m : MeasurableSet J)
    (e : (∫⁻ w, Initial.ticketFee F n ψ J (w,z) ∂Initial.law F.extended)
        ≤ ENNReal.ofReal (smallCost n)) :
    (Initial.law F.extended).real (marked F ψ J n z) ≤ smallCost n := by
  have i : MeasurableSet (marked F ψ J n z) :=
    (Initial.ticket_meas F n ψ m).preimage (measurable_id.prodMk measurable_const)
  have d : Initial.law F.extended (marked F ψ J n z) ≤ ENNReal.ofReal (smallCost n) := by
    refine le_trans ?_ e
    rw [←setLIntegral_one,←lintegral_indicator i]
    refine lintegral_mono fun w => ?_
    by_cases h : w ∈ marked F ψ J n z
    · rw [indicator_of_mem h,Initial.ticketFee,indicator_of_mem (show (w,z) ∈ Initial.ticket F n ψ J from h)]
      exact Initial.charge_one g.base ψ (w,z)
    · rw [indicator_of_notMem h]
      exact bot_le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top d).trans_eq
    (ENNReal.toReal_ofReal (small_pos g.pos).le)

end
end CoulombR12.Fan
