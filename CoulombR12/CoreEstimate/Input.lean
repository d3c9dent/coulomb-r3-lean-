import CoulombR12.CoreEstimate.Setup

/-! Budget for the inner comparison and tail in units of the external primitive plus the natural radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoreEstimate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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

structure Input (cal : Calibration B) (f : Profile P e.left e.right) (β C₇ s H G : ℝ) :
    Prop extends Match cal f, Center f C₇ s H where
  actual : Actual B P
  size : 3 ≤ P.N
  scale : raw P e s ≤ range B β
  narrow : P.r e.left e.right s ≤ f.Q / (2 * cal.Cq)
  width_le : H ≤ 1
  width_price : f.Q*H ≤ 4*radius P.N f.Q
  minimum : f.p ≤ radius P.N f.Q
  radius_le : radius P.N f.Q ≤ G
  signal_le : signal B e P.t₁ ≤ G
  smallness : inner cal C₇ * G < slope cal.c C₇ * f.Q / 2

variable (d : Input cal f β C₇ s H G)
include d
lemma Input.cp : 0 < slope cal.c C₇ := slope_pos cal.cp (zero_le_one.trans d.toCenter.one)
lemma Input.gp : 0 < G := (Marks.radius_pos P.hN f.hQ).trans_le d.radius_le

lemma Input.budget : Budget f G H (slope f.c C₇) (debit cal C₇ * G) := by
  have h := d.toCenter
  have c := h.one
  have l := d.cp
  have i := inner_pos cal c
  have p := cal.pos2
  have t := cal.tp
  have g := d.gp
  have b : 0 < C₇ := zero_lt_one.trans_le c
  have a : 0 < debit cal C₇ := by unfold debit;positivity
  refine ⟨h.short,(mul_pos a g).le,h.pos,?_,?_⟩
  · rw [add_mul,mul_assoc _ f.Q,d.toMatch.mass]
    have u : f.Q*H ≤ 4*G := d.width_price.trans (mul_le_mul_of_nonneg_left
      d.radius_le (by norm_num))
    refine (add_le_add (mul_le_of_le_one_right (by positivity : 0 ≤ 2*G) d.width_le)
      (mul_le_mul (mul_le_mul_of_nonneg_left d.deflect p.le) u
        (mul_pos f.hQ h.short).le (mul_pos p t).le)).trans ?_
    unfold debit
    linarith only [mul_pos (div_pos p l) g,mul_pos b g,mul_pos i g]
  rw [d.toMatch.mass,d.lower]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left d.radius_le (div_pos p l).le)).trans
  unfold debit
  linarith only [mul_pos (mul_pos p t) g,mul_pos b g,mul_pos i g]

lemma Input.allowance :
    P.r e.left e.right s + (2*G+inner cal C₇*G) ≤ debit cal C₇ * G := by
  have p := cal.pos2
  have t := cal.tp
  have l := d.cp
  have g := d.gp
  have a := d.central.trans (mul_le_mul_of_nonneg_left (d.minimum.trans d.radius_le)
    (zero_le_one.trans d.toCenter.one))
  unfold debit
  linarith only [a,mul_pos (mul_pos p t) g,mul_pos (div_pos p l) g]

end
end CoulombR12.CoreEstimate
