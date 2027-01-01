import CoulombR12.ScatteredPair.Scale
import CoulombR12.JumpReading.Lift

/-! From a finite switch to the exact velocities of the two asymptotic flights. -/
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

lemma speed_control (d : Input cal f β C₇ s H G)
    (m : Motion B cal f s β K) (date : b ∈ Icc 0 P.t₁) (time : b-s = direction k H)
    (hi : highPin cal β C₇ ≤ f.Dscale) :
    dist (K.v b) (Wside e s k) ≤ tailCost cal β * G := by
  have l := scale d
  have sub : Icc 0 P.t₁ ⊆ Icc 0 K.T :=
    Icc_subset_Icc_right (d.actual.stop.trans_eq m.total.symm)
  have h := radius_transfer P.hN f.hQ f.p_pos l.low l.high
    (zero_lt_one.trans_le d.toCenter.one) hi d.long
  exact (l.for_solution (sub d.date) (sub date) m.count (Prod.ext m.anchor m.speed) k time
    d.toCenter.short (d.central.trans h)).trans ((rate_radius P.hN f.hQ d.long).trans
      (mul_le_mul_of_nonneg_left d.radius_le (error_pos l.low l.high).le))

lemma split (e : LocalEdge P) (s : ℝ) (W : R3) :
    let v := (1/2:ℝ) • (P.v e.left s+P.v e.right s)
    SignedFlight.first P e s W = (P.x e.left s,v+(1/2:ℝ) • W) ∧
    SignedFlight.second P e s W = (P.x e.left s,v-(1/2:ℝ) • W) := by
  dsimp [SignedFlight.first,SignedFlight.second,GroupSystem.vRel]
  constructor <;> refine Prod.ext rfl ?_ <;> dsimp only <;> module

lemma change (e : LocalEdge P) (s : ℝ) (U W : R3) :
    dist (SignedFlight.first P e s U) (SignedFlight.first P e s W) ≤ dist U W ∧
    dist (SignedFlight.second P e s U) (SignedFlight.second P e s W) ≤ dist U W := by
  rw [(split e s U).1,(split e s W).1,(split e s U).2,(split e s W).2]
  simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,← smul_sub,norm_smul,Real.norm_eq_abs]
  rw [norm_sub_rev W U]
  simp only [max_le_iff]
  norm_num
  grind [norm_nonneg]

def driftCost (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ) :=
  drift cal C₇+growth F.toDensity * tailCost cal β

def left (e : LocalEdge P) (s : ℝ) (k : Bool) :=
  SignedFlight.first P e s (Wside e s k)
def right (e : LocalEdge P) (s : ℝ) (k : Bool) :=
  SignedFlight.second P e s (Wside e s k)

theorem approximation (d : Input cal₀ f β C₇ s H G)
    (hi : highPin cal₀ β C₇ ≤ f.Dscale)
    (leg : Arc f s b t H (slope f.c C₇)) (time : b-s = direction k H) :
    ‖history P t e.left-F.toDensity.move s t (left e s k)‖ ≤ driftCost F cal₀ β C₇*G ∧
    ‖history P t e.right-F.toDensity.move s t (right e s k)‖ ≤ driftCost F cal₀ β C₇*G := by
  obtain ⟨K,g⟩ := CoreEstimate.simultaneous d
  have m := g leg
  have h := speed_control d m.toMotion leg.mid time hi
  have u := change e s (K.v b) (Wside e s k)
  have sub : Icc 0 P.t₁ ⊆ Icc 0 T := Icc_subset_Icc_right d.actual.stop
  have aux (x y z : PhasePoint) (xy : ‖x-F.toDensity.move s t y‖ ≤ drift cal₀ C₇ * G)
      (yz : dist y z ≤ dist (K.v b) (Wside e s k)) :
      ‖x-F.toDensity.move s t z‖ ≤ driftCost F cal₀ β C₇ * G := by
    rw [driftCost,add_mul,mul_assoc,← dist_eq_norm]
    exact (dist_triangle _ (F.toDensity.move s t y) _).trans (add_le_add
      ((dist_eq_norm ..).trans_le xy)
      (((F.toDensity.move_lipschitz (sub leg.pin) (sub leg.last)).dist_le_mul y z).trans
        (mul_le_mul_of_nonneg_left (yz.trans h) (growth_pos _).le)))
  exact ⟨aux _ _ _ m.left u.1,aux _ _ _ m.right u.2⟩

end
end CoulombR12.ScatteredPair
