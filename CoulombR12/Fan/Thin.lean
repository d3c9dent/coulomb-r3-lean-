import CoulombR12.Fan.Prices

/-! The second interior label is rarely close for a long time to the fixed first endpoint. The cost is paid after dropping its next edge. -/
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

def timesNear (B : IntervalBackground) (s p : ℝ) (X : ℝ → PhasePoint) :=
  {w : PhasePoint × ℝ | supported B w.1 ∧ w.2 ∈ together s p X (free B w.1)}

lemma times_meas (B : IntervalBackground) (s p : ℝ) (hx : Measurable X) :
    MeasurableSet (timesNear B s p X) :=
  (measurableSet_le (measurable_fst.fst.norm.add measurable_fst.snd.norm) measurable_const).inter
    ((measurable_snd measurableSet_Icc).inter (aim_meas B hx measurable_snd measurable_fst p))

def longStay (B : IntervalBackground) (s N R : ℝ) (X : ℝ → PhasePoint) :=
  {z | allowance N ≤ fibre volume (timesNear B s (scope N R) X) z}

lemma stay_meas (B : IntervalBackground) (s N R : ℝ) (hx : Measurable X) :
    MeasurableSet (longStay B s N R X) :=
  measurableSet_le measurable_const (fibre_meas volume (times_meas B _ _ hx))

lemma short_stay (v : z ∉ longStay B s N R X) (hz : supported B z) :
    volume.real (together s (scope N R) X (free B z)) ≤ allowance N := by
  have l : Prod.mk z ⁻¹' timesNear B s (scope N R) X = together s (scope N R) X (free B z) := by
    ext t
    exact (and_iff_right hz)
  exact le_of_not_ge fun m => v (by change allowance N ≤ volume.real (Prod.mk z ⁻¹' timesNear B s (scope N R) X); rw [l]; exact m)

theorem thin (g : Prices B R n) (rn : 0 ≤ R) (hs : s ≤ B.T)
    (hx : Measurable X) :
    (Initial.law B).real (longStay B s n R X) ≤ smallCost n := by
  let E := timesNear B s (scope n R) X
  have w : 0 ≤ scope n R := by unfold scope swept; positivity [short_pos (zero_lt_one.trans_le g.base)]
  have j : ∀ t ∈ Icc 0 s, (Initial.law B).real ((fun z => (z,t)) ⁻¹' E) ≤
      cubic B * scope n R ^ 3 :=
    fun t ht => ball_cost (Icc_subset_Icc le_rfl hs ht) w (X t).1 (fun _ q => ⟨q.1,q.2.2⟩)
  apply le_of_mul_le_mul_left _ (allowance_pos (zero_lt_one.trans_le g.base))
  refine (pay (times_meas B s _ hx) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
    (fun _ h => h.2.1) j (allowance_pos (zero_lt_one.trans_le g.base)) (G:=longStay B s n R X) (fun _ a => a)).trans ?_
  rw [Real.volume_real_Icc,sub_zero]
  exact (mul_le_of_le_one_left (by positivity [cubic_nn B]) (max_le (hs.trans B.hT_le_one)
    zero_le_one)).trans g.thin

end
end CoulombR12.Fan
