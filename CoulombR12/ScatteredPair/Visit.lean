import CoulombR12.ScatteredPair.Flights
import CoulombR12.ScatteredPair.Side

/-! Observation on the same side and incoming extrapolation to every time in the prescribed interval. -/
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

open Returns (growth growth_pos)

/-- The signed difference of the two unforced positions, launched at the
parent position with velocities v_c ± W/2. -/
def difference (F : FlowData a T) (e : LocalEdge P) (s t : ℝ) (k : Bool) :=
  (F.toDensity.move s t (left e s k)).1 - (F.toDensity.move s t (right e s k)).1

theorem observation (d : Input cal₀ f β C₇ s H G)
    (hi : highPin cal₀ β C₇ ≤ f.Dscale)
    (ht : t ∈ Icc 0 P.t₁) (far : f.lag/3 ≤ |t-s|)
    (hit : P.r e.left e.right t ≤ r) (rp : radius P.N f.Q ≤ r)
    (small : r ≤ slope f.c C₇*(f.Q*(f.lag/3))) :
    ∃ v ∈ uIcc s t, f.lag/2 ≤ |v-s| ∧ v ∈ Icc 0 P.t₁ ∧
      ‖difference F e s v (side s t)‖ ≤ r+2*driftCost F cal₀ β C₇*G := by
  obtain ⟨v,hv,leg,l,b⟩ := before d.toCenter ht far hit rp small
  have w := approximation d hi leg (add_sub_cancel_left ..)
  refine ⟨v,hv,l,leg.last,?_⟩
  rw [difference,←dist_eq_norm,dist_comm]
  exact (JumpReading.dist_le e w.1 w.2).trans (by linarith only [b])

def follows (F : FlowData a T) (P : GroupSystem n) (i : Fin n) (s : ℝ)
    (z : PhasePoint) (R : ℝ) :=
  ∀ t ∈ Icc 0 T, dist (F.toDensity.move 0 t (history P 0 i)) (F.toDensity.move s t z) ≤ R

lemma extend_zero (hs : s ∈ Icc 0 T)
    (h : ‖history P 0 i - F.toDensity.move s 0 z‖ ≤ R) :
    follows F P i s z (growth F.toDensity*R) := by
  intro t ht
  have e := (F.toDensity.move_lipschitz F.origin ht).dist_le_mul
    (history P 0 i) (F.toDensity.move s 0 z)
  rw [F.toDensity.move_comp hs F.origin ht] at e
  exact e.trans (mul_le_mul_of_nonneg_left ((dist_eq_norm ..).trans_le h) (growth_pos _).le)

theorem extrapolate (d : Input cal₀ f β C₇ s H G)
    (hi : highPin cal₀ β C₇ ≤ f.Dscale) (ss : f.ss ≤ 1) (hs : H ≤ s) :
    follows F P e.left s (left e s false) (growth F.toDensity*(driftCost F cal₀ β C₇*G)) ∧
    follows F P e.right s (right e s false) (growth F.toDensity*(driftCost F cal₀ β C₇*G)) := by
  have leg := d.toCenter.incoming ss
  rw [min_eq_left hs] at leg
  have z := approximation d hi leg (k:=false) (by simp [direction])
  have date : s ∈ Icc 0 T := Icc_subset_Icc_right d.actual.stop d.date
  exact ⟨extend_zero date z.1,extend_zero date z.2⟩

end
end CoulombR12.ScatteredPair
