import CoulombR12.LaunchReading.Location

/-! The actual visit, its observation and the two inverse images on the specified side. -/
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

structure Seen (F : FlowData a T) (e : LocalEdge P) (s L δ p : ℝ) (k : Bool) : Prop where
  first : dist (history P 0 e.left) (lift F s (ScatteredPair.left e s k)) ≤ δ
  second : dist (history P 0 e.right) (lift F s (ScatteredPair.right e s k)) ≤ δ
  hit : ∃ t ∈ Icc 0 T, L/4 ≤ |t-s| ∧ ‖ScatteredPair.difference F e s t k‖ ≤ p

def allowance (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ) :=
  1+2*ScatteredPair.price F cal β C₇

lemma allowance_one (F : FlowData a T) (cal : Calibration F.base) (β : ℝ)
    (h : 1 ≤ C₇) : 1 ≤ allowance F cal β C₇ :=
  le_add_of_nonneg_right (by positivity [ScatteredPair.price_pos F cal β h])

theorem observed (d : Input cal₀ f β C₇ s H G)
    (hi : highPin cal₀ β C₇ ≤ f.Dscale)
    (ht : t ∈ Icc 0 P.t₁) (far : f.lag/3 ≤ |t-s|) (hit : P.r e.left e.right t ≤ r)
    (rp : radius P.N f.Q ≤ r) (small : r ≤ slope f.c C₇*(f.Q*(f.lag/3))) :
    Seen F e s f.lag (offset F cal₀ β C₇*(G+pulse f))
      (r+2*driftCost F cal₀ β C₇*G) (ScatteredPair.side s t) := by
  obtain ⟨v,hv,leg,l,b⟩ := ScatteredPair.before d.toCenter ht far hit rp small
  have w := ScatteredPair.approximation d hi leg (add_sub_cancel_left ..)
  obtain ⟨K,m⟩ := CoreEstimate.journey d leg
  have u := ScatteredPair.speed_control d m.toMotion leg.mid (add_sub_cancel_left ..) hi
  have y := ScatteredPair.change e s (K.v (s+Scattering.direction (ScatteredPair.side s t) H))
    (Wside e s (ScatteredPair.side s t))
  refine ⟨locate d (Or.inl ⟨rfl,rfl⟩) m.left_at (y.1.trans u),
    locate d (Or.inr ⟨rfl,rfl⟩) m.right_at (y.2.trans u),
    v,Icc_subset_Icc_right d.actual.stop leg.last,by linarith only [l,f.law.lp],?_⟩
  rw [ScatteredPair.difference,←dist_eq_norm,dist_comm]
  exact (JumpReading.dist_le e w.1 w.2).trans (by linarith only [b])

theorem actual (u : ScatteredPair.Large cal₀ β C₇ ξ P.N)
    (xp : 0 < ξ) (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D)
    (ht : t ∈ Icc 0 P.t₁) (far : f.lag/3 ≤ |t-s|) (hit : P.r e.left e.right t ≤ r) :
    Seen F e s f.lag (offset F cal₀ β C₇*(2*D+radius P.N f.Q+pulse f))
      (allowance F cal₀ β C₇*(r+D)) (ScatteredPair.side s t) := by
  have w : r ≤ slope f.c C₇*(f.Q*(f.lag/3)) := by
    rw [d.lower,d.cell]
    exact (d.small.trans (mul_le_mul_of_nonneg_right (min_le_left ..) f.hQ.le)).trans_eq (by ring)
  have a := observed (ScatteredPair.setup u xp d) (ScatteredPair.scales d.toMatch u d.level).1
    ht far hit d.radius_le w
  obtain ⟨v,m,l,b⟩ := a.hit
  refine ⟨a.first,a.second,v,m,l,b.trans ?_⟩
  have y := ScatteredPair.drift_pos F cal₀ β (f.pin_one d.date d.central)
  have rp := (Marks.radius_pos P.hN f.hQ).trans_le d.radius_le
  have z := le_mul_of_one_le_left y.le (Returns.growth_one F.toDensity F.base.hT.le)
  unfold allowance ScatteredPair.price
  linarith only [d.nonneg,rp,mul_pos y rp,mul_nonneg y.le d.nonneg,
    mul_le_mul_of_nonneg_left d.radius_le y.le,
    mul_le_mul_of_nonneg_right z (add_nonneg rp.le d.nonneg)]

end
end CoulombR12.LaunchReading
