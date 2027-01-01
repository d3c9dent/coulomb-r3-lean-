import CoulombR12.ComparisonVisit.Core

/-! Recover both initial preimage bounds from an extrapolated hit alone. Only the comparison up to the nearer end of the core enters. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ComparisonVisit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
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
open LaunchReading
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- A hit of the extrapolated position on the side available at t.
No bound on the separation of the physical pair at t occurs here. -/
def observation (F : FlowData a T) (e : LocalEdge P) (s L p : ℝ) :=
  ∃ t ∈ Icc 0 P.t₁, L/4 ≤ |t-s| ∧
    ‖ScatteredPair.difference F e s t (ScatteredPair.side s t)‖ ≤ p

theorem direct (u : ScatteredPair.Large cal₀ β C₇ ξ P.N)
    (xp : 0 < ξ) (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D)
    (hit : observation F e s f.lag (allowance F cal₀ β C₇*(r+D))) :
    ∃ k, Seen F e s f.lag (charge F cal₀ β C₇*(2*(r+D)+pulse f))
      (allowance F cal₀ β C₇*(r+D)) k := by
  obtain ⟨t,ht,l,b⟩ := hit
  have a := ScatteredPair.setup u xp d
  have leg := endcap a.toCenter ht ((quarter u xp d).trans l)
  obtain ⟨K,m⟩ := CoreEstimate.journey a leg
  have rate := ScatteredPair.speed_control a m.toMotion leg.mid
    (k:=ScatteredPair.side s t) (add_sub_cancel_left ..)
    (ScatteredPair.scales d.toMatch u d.level).1
  have y := ScatteredPair.change e s
    (K.v (s+Scattering.direction (ScatteredPair.side s t) (radius P.N f.Q/f.Q)))
    (Wside e s (ScatteredPair.side s t))
  have c := f.pin_one d.date d.central
  have p := offset_pos F cal₀ β c
  have z := ScatteredPair.price_pos F cal₀ β c
  have w := Marks.radius_pos P.hN f.hQ
  have r₀ := w.trans_le d.radius_le
  have dn := d.nonneg
  have pu := pulse_pos f
  have g : offset F cal₀ β C₇*(2*D+radius P.N f.Q+pulse f) ≤
      charge F cal₀ β C₇*(2*(r+D)+pulse f) :=
    mul_le_mul (le_add_of_nonneg_right z.le) (by linarith only [d.radius_le,r₀])
      (by positivity) (charge_pos F cal₀ β c).le
  exact ⟨_,(locate a (Or.inl ⟨rfl,rfl⟩) m.left_at (y.1.trans rate)).trans g,
    (locate a (Or.inr ⟨rfl,rfl⟩) m.right_at (y.2.trans rate)).trans g,
    t,Icc_subset_Icc_right d.physical.stop ht,l,b⟩

end
end CoulombR12.ComparisonVisit
