import CoulombR12.ScatteredPair.Pin

/-! The two conclusions of part (i) in the manuscript scales, with the same constant. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteredPair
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
open CoreEstimate Scattering
variable {k : Bool}
variable {ξ : ℝ}

def price (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ) :=
  1+4*Returns.growth F.toDensity*driftCost F cal β C₇

lemma price_pos (F : FlowData a T) (cal : Calibration F.base) (β : ℝ) (h : 1 ≤ C₇) :
    0 < price F cal β C₇ := by
  have g := Returns.growth_pos F.toDensity
  have w := drift_pos F cal β h
  unfold price;positivity

theorem incoming (u : Large cal₀ β C₇ ξ P.N) (xp : 0 < ξ) (d : Pin cal₀ f β C₇ ξ s r D)
    (ss : f.ss ≤ 1) (hs : halfCore P.N f.Q ≤ s) :
    follows F P e.left s (left e s false) (price F cal₀ β C₇*(radius P.N f.Q+D)) ∧
    follows F P e.right s (right e s false) (price F cal₀ β C₇*(radius P.N f.Q+D)) := by
  obtain ⟨h,_,j⟩ := scales d.toMatch u d.level
  have b := extrapolate (setup u xp d) h ss (j.trans hs)
  have p := Marks.radius_pos P.hN f.hQ
  have y := drift_pos F cal₀ β (f.pin_one d.date d.central)
  have g := Returns.growth_pos F.toDensity
  have l : Returns.growth F.toDensity*(driftCost F cal₀ β C₇*(2*D+radius P.N f.Q)) ≤
      price F cal₀ β C₇*(radius P.N f.Q+D) := by
    unfold price
    linarith only [d.nonneg,p,mul_pos (mul_pos g y) p,mul_nonneg (mul_pos g y).le d.nonneg]
  exact ⟨fun t ht => (b.1 t ht).trans l,fun t ht => (b.2 t ht).trans l⟩

/-- Lemma encounter:jump (i), uniformly above a fixed positive height exponent.
The tolerance and the cost depend only on the comparison parameters. -/
theorem lemma_jump_i (u : Large cal₀ β C₇ ξ P.N) (xp : 0 < ξ) (d : Pin cal₀ f β C₇ ξ s r D)
    (ht : t ∈ Icc 0 P.t₁) (far : f.lag/3 ≤ |t-s|) (hit : P.r e.left e.right t ≤ r) :
    (∃ v ∈ uIcc s t, f.lag/4 ≤ |v-s| ∧ v ∈ Icc 0 P.t₁ ∧
      ‖difference F e s v (side s t)‖ ≤ price F cal₀ β C₇*(r+D)) ∧
    (halfCore P.N f.Q ≤ s → f.ss ≤ 1 →
      follows F P e.left s (left e s false) (price F cal₀ β C₇*(radius P.N f.Q+D)) ∧
      follows F P e.right s (right e s false) (price F cal₀ β C₇*(radius P.N f.Q+D))) := by
  refine ⟨?_,fun hs ss => incoming u xp d ss hs⟩
  have w : r ≤ slope f.c C₇*(f.Q*(f.lag/3)) := by
    rw [d.lower,d.cell]
    exact (d.small.trans (mul_le_mul_of_nonneg_right (min_le_left ..) f.hQ.le)).trans_eq (by ring)
  obtain ⟨v,hv,p,q,l⟩ := observation (setup u xp d) (scales d.toMatch u d.level).1 ht far
    hit d.radius_le w
  refine ⟨v,hv,by linarith only [p,f.law.lp],q,l.trans ?_⟩
  have y := drift_pos F cal₀ β (f.pin_one d.date d.central)
  have rp := (Marks.radius_pos P.hN f.hQ).trans_le d.radius_le
  have z := le_mul_of_one_le_left y.le (Returns.growth_one F.toDensity F.base.hT.le)
  unfold price
  linarith only [d.nonneg,mul_pos y rp,mul_le_mul_of_nonneg_left d.radius_le y.le,
    mul_le_mul_of_nonneg_right z (add_nonneg rp.le d.nonneg)]

end
end CoulombR12.ScatteredPair
