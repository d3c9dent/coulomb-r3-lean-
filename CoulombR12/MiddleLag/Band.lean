import CoulombR12.MiddleLag.Fee

/-! Localize the second date to a band of width at most twice its upper lag. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MiddleLag
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (cost raw raw_m edge active upper keep Borel kept_m)
variable (F : FlowData a T) (i j : Bin n C) {E : ℝ}

def band (d r : ℝ) (x z : PhasePoint) : PairIntegral.Pair :=
  keep (fun _ s t => d ≤ |t-s| ∧ |t-s| ≤ r ∧ |t-s| ≤ Local.localTime F.toDensity.M)
    (raw F i j x z)

lemma band_m (d r : ℝ) (x z : PhasePoint) : Borel (band F i j d r x z) :=
  kept_m ((measurableSet_le measurable_const (measurable_snd.snd.sub measurable_snd.fst).abs).inter
    ((measurableSet_le (measurable_snd.snd.sub measurable_snd.fst).abs measurable_const).inter
      (measurableSet_le (measurable_snd.snd.sub measurable_snd.fst).abs measurable_const))) (raw_m ..)

lemma band_at (n₁ : 1 ≤ (n:ℝ)) (cn : 0 ≤ C) (fi : fine i) (fj : fine j)
    (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (dp : 0 < d) (r : ℝ) (x z : PhasePoint) :
    (∫⁻ y, band F i j d r x z y s t) ≤ (Icc (s-r) (s+r)).indicator
      (fun _ => ENNReal.ofReal (price C d n)) t := by
  by_cases k : d ≤ |t-s| ∧ |t-s| ≤ r ∧ |t-s| ≤ Local.localTime F.toDensity.M
  · have m : t ∈ Icc (s-r) (s+r) := by
      obtain ⟨b,c⟩ := abs_le.mp k.2.1
      exact ⟨by linarith,by linarith⟩
    rw [indicator_of_mem m]
    simp only [band,keep,ite_eq_left k]
    exact at_dates F i j n₁ cn fi fj hs ht dp k.1 k.2.2 x z
  simp only [band,keep,ite_eq_right k,lintegral_zero]
  exact bot_le

lemma at_time (n₁ : 1 ≤ (n:ℝ)) (cn : 0 ≤ C) (fi : fine i) (fj : fine j)
    (hs : s ∈ Icc (-a) T) (dp : 0 < d) (r : ℝ) (x z : PhasePoint) :
    (∫⁻ t in Icc (-a) T, ∫⁻ y, band F i j d r x z y s t) ≤
      ENNReal.ofReal (price C d n*(2*r)) := by
  refine (setLIntegral_mono' measurableSet_Icc
    (fun t ht => band_at F i j n₁ cn fi fj hs ht dp r x z)).trans
    ((setLIntegral_le_lintegral _ _).trans_eq ?_)
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    ←ENNReal.ofReal_mul (price_nn C dp.le n),show s+r-(s-r) = 2*r by ring]

end
end CoulombR12.MiddleLag
