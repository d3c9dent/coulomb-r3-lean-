import CoulombR12.CoreEstimate.Journey
import CoulombR12.Scattering.Radius
import CoulombR12.JumpArc.Distant

/-! The pin phase sets both asymptotic speed bounds, uniformly in the pair. -/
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

def initial (e : LocalEdge P) (s : ℝ) : PhasePoint :=
  (P.x e.left s - P.x e.right s,P.vRel e.left e.right s)

def low (cal : Calibration B) := (16*cal.Cq^2)⁻¹

def Wside (e : LocalEdge P) (s : ℝ) (k : Bool) :=
  velocity P.N (initial e s) k

def tailCost (cal : Calibration B) (β : ℝ) := Scattering.error (low cal) (speedCost cal β)
def highPin (cal : Calibration B) (β C₇ : ℝ) := (4*speedCost cal β / low cal * C₇)^2

lemma scale (d : Input cal f β C₇ s H G) :
    Scale P.N (initial e s) f.Q (low cal) (speedCost cal β) := by
  have hr := f.hsep s d.date
  have np := P.hN
  have q := f.hQ
  have h : 1 ≤ cal.Cq := d.ratio ▸ f.hCq
  have l := zero_lt_one.trans_le h
  have hR := CoreEstimate.range_one B β
  have k := zero_lt_one.trans_le hR
  have hC : 1 ≤ speedCost cal β := by
    unfold speedCost
    exact le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hC
  let j := (Real.sqrt (P.N * P.r e.left e.right s))⁻¹
  have jp : 0 ≤ j := by unfold j;positivity
  have jsq : j ^ 2 = (P.N * P.r e.left e.right s)⁻¹ := by
    unfold j;rw [inv_pow,Real.sq_sqrt (by positivity)]
  have he : energy P.N (initial e s) = 1/2 * ‖P.vRel e.left e.right s‖^2 + 2*j^2 := by
    rw [jsq,← div_eq_mul_inv];rfl
  have hx := f.hq s d.date
  rw [d.ratio] at hx
  change f.Q / cal.Cq ≤ min 1 (CoreEstimate.raw P e s) ∧
    min 1 (CoreEstimate.raw P e s) ≤ cal.Cq * f.Q at hx
  refine ⟨np,norm_pos_iff.mp hr,q,by unfold low;positivity,hp,?_,?_,?_⟩
  · have u : (16*cal.Cq^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    exact u.trans (by nlinarith)
  · have a := hx.1.trans (min_le_right ..)
    change f.Q / cal.Cq ≤ P.r e.left e.right s + ‖P.vRel e.left e.right s‖ + j at a
    have u : f.Q / (2*cal.Cq) ≤ ‖P.vRel e.left e.right s‖ + j := by
      linarith only [a,d.narrow,show f.Q/cal.Cq = 2*(f.Q/(2*cal.Cq)) by ring]
    have x := pow_le_pow_left₀ (by positivity : 0 ≤ f.Q / (2*cal.Cq)) u 2
    rw [he,show low cal*f.Q^2 = 1/4*(f.Q/(2*cal.Cq))^2 by unfold low;ring]
    nlinarith only [x,sq_nonneg (‖P.vRel e.left e.right s‖-j),sq_nonneg j]
  have a : CoreEstimate.raw P e s ≤ CoreEstimate.range B β * min 1 (CoreEstimate.raw P e s) := by
    rcases le_total (CoreEstimate.raw P e s) 1 with y|y
    · rw [min_eq_right y]
      exact le_mul_of_one_le_left (by unfold CoreEstimate.raw;positivity) hR
    rw [min_eq_left y,mul_one];exact d.scale
  have u := a.trans (mul_le_mul_of_nonneg_left hx.2 k.le)
  rw [← mul_assoc] at u
  change P.r e.left e.right s + ‖P.vRel e.left e.right s‖ + j ≤ _ at u
  have uv : ‖P.vRel e.left e.right s‖ ≤ (CoreEstimate.range B β*cal.Cq)*f.Q :=
    by linarith only [hr,jp,u]
  have uj : j ≤ (CoreEstimate.range B β*cal.Cq)*f.Q :=
    by linarith only [hr,u,norm_nonneg (P.vRel e.left e.right s)]
  rw [Real.sqrt_le_iff,he]
  refine ⟨by positivity,?_⟩
  apply le_trans (b:=6*(CoreEstimate.range B β*cal.Cq*f.Q)^2)
  · linarith only [pow_le_pow_left₀ (norm_nonneg _) uv 2,pow_le_pow_left₀ jp uj 2,
      sq_nonneg (CoreEstimate.range B β*cal.Cq*f.Q)]
  rw [mul_pow,mul_pow (speedCost ..),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold speedCost
  nlinarith only [sq_nonneg (6*(CoreEstimate.range B β*cal.Cq)^2),sq_nonneg (CoreEstimate.range B β*cal.Cq)]

end
end CoulombR12.ScatteredPair
