import CoulombR12.LaunchReading.Lag
import CoulombR12.LaunchReading.Independent
import CoulombR12.LaunchCost.Capacity

/-! Converting the shorter observed lag to the dated two-flight signal or the total-mass regime. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchReading
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}
open CoreEstimate (Input Journey Match speedCost debit)
open Scattering (halfCore)
open ScatteredPair (Wside highPin tailCost driftCost)
open Returns (growth growth_pos Threshold Weights)
open JumpReading (lift)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
  {x y : PhasePoint} {η L₁ c₁ ρ E : ℝ}
variable {k : Bool}
variable {ξ : ℝ}

def enlargement (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ) :=
  max (allowance F cal β C₇) (allowance F cal β C₇/lower cal)

def speed (cal : Calibration B) (β : ℝ) := 1+2*speedCost cal β

lemma speed_one (cal : Calibration B) (β : ℝ) : 1 ≤ speed cal β := by
  unfold speed speedCost
  exact le_add_of_nonneg_right (by positivity)

lemma enlargement_one (F : FlowData a T) (cal : Calibration F.base) (β : ℝ) (h : 1 ≤ C₇) :
    1 ≤ enlargement F cal β C₇ := (allowance_one F cal β h).trans (le_max_left ..)

lemma seen (d : Input cal₀ f β C₇ s H G) {J : Set PhasePoint}
    (hp : 0 ≤ p) (sq : q ≤ f.Q)
    (fit : enlargement F cal₀ β C₇*p ≤ R)
    (left : lift F s (ScatteredPair.left e s k) ∈ J)
    (right : lift F s (ScatteredPair.right e s k) ∈ J)
    (hit : ∃ t ∈ Icc 0 T, f.lag/4 ≤ |t-s| ∧
      ‖ScatteredPair.difference F e s t k‖ ≤ allowance F cal₀ β C₇*p)
    (big : DatedPin.limit F C M*R < q) :
    JumpReading.Seen F J R s (lift F s (ScatteredPair.left e s k)) (-Wside e s k) := by
  have hs : s ∈ Icc 0 T := Icc_subset_Icc_right d.actual.stop d.date
  have w : allowance F cal₀ β C₇*p ≤ R := (mul_le_mul_of_nonneg_right
    (le_max_left ..) hp).trans fit
  have u := zero_lt_one.trans_le (allowance_one F cal₀ β d.toCenter.one)
  have rn := (mul_nonneg u.le hp).trans w
  obtain ⟨t,ht,far,l⟩ := hit
  have g : Initial.lag F ≤ |t-s| := by
    change cell F.base.T F.base.L0 / 2 ≤ _
    rw [←d.cell]
    by_contra! h
    have t := (cost_lag d ht far h.le k).trans l
    have a := (mul_le_mul_of_nonneg_right
      (le_max_right (allowance F cal₀ β C₇) (allowance F cal₀ β C₇/lower cal₀)) hp).trans fit
    rw [div_mul_eq_mul_div,div_le_iff₀ (low_pos cal₀)] at a
    have b := (le_mul_of_one_le_left rn (DatedPin.limit_lo F C M)).trans_lt (big.trans_le sq)
    linarith only [a,t,mul_lt_mul_of_pos_left b (low_pos cal₀)]
  unfold JumpReading.Seen ScatteredPair.left
  rw [JumpReading.back hs]
  unfold ScatteredPair.left at left
  unfold ScatteredPair.right at right
  refine ⟨_,_,⟨right,left,s,hs,t,ht,g,?_,?_⟩,by rw [dist_self];exact rn,
    by rw [dist_self];exact rn⟩
  · rw [JumpReading.gap hs hs,F.toDensity.move_self hs,F.toDensity.move_self hs]
    exact (dist_self _).trans_le rn
  rw [JumpReading.gap hs ht,dist_comm,dist_eq_norm]
  exact l.trans w

end
end CoulombR12.LaunchReading
