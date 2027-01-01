import CoulombR12.ScatteredPair.Small

/-! A central physical pin with an arbitrary off-pair primitive small compared with Q. -/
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

structure Pin (cal : Calibration B) (f : Profile P e.left e.right)
    (β C₇ ξ s r D : ℝ) : Prop extends Match cal f where
  physical : Actual B P
  date : s ∈ Icc 0 P.t₁
  central : P.r e.left e.right s ≤ C₇*f.p
  bounded : CoreEstimate.raw P e s ≤ CoreEstimate.range B β
  level : P.N^ξ ≤ f.Dscale
  radius_le : radius P.N f.Q ≤ r
  small : r ≤ tolerance cal C₇*f.Q
  ext : signal B e P.t₁ ≤ 2*D
  nonneg : 0 ≤ D
  off : D ≤ tolerance cal C₇*f.Q

theorem setup (u : Large cal β C₇ ξ P.N) (xp : 0 < ξ) (d : Pin cal f β C₇ ξ s r D) :
    Input cal f β C₇ s (radius P.N f.Q / f.Q) (2*D+radius P.N f.Q) := by
  have x := u.funds
  have np := P.hN
  have nn : 1 ≤ P.N := by linarith [x.size]
  have z := JumpScale.ratio d.toMatch nn d.level (by linarith : 5*(ξ/5) ≤ ξ) x.theta
  have q := f.hQ
  have rp := Marks.radius_pos np q
  have c := f.pin_one d.date d.central
  have cp := zero_lt_one.trans_le c
  have sp := slope_pos cal.cp cp.le
  have a : radius P.N f.Q * P.N^(ξ/5) ≤ f.Q :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nn
      (by linarith : ξ/5 ≤ 2*(ξ/5))) rp.le).trans z
  have w : radius P.N f.Q / f.Q * P.N^(ξ/5) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one q];exact a
  have mn : f.p ≤ radius P.N f.Q := by
    rw [f.relations.1]
    exact div_le_self rp.le (Real.one_le_sqrt.mpr ((Real.one_le_rpow nn xp.le).trans d.level))
  have lag := x.lag
  rw [←d.cell,div_le_iff₀ f.law.lp] at lag
  have y : f.Q*(radius P.N f.Q / f.Q) = radius P.N f.Q := mul_div_cancel₀ _ q.ne'
  refine ⟨d.toMatch,⟨d.date,d.central,?_,y.ge⟩,d.physical,x.size,d.bounded,?_,?_,
    y.le.trans (by linarith),mn,le_add_of_nonneg_left (by positivity [d.nonneg]),
    d.ext.trans (le_add_of_nonneg_right rp.le),?_⟩
  · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np (ξ/5))
    linarith only [lag,w]
  · have cq := zero_lt_one.trans_le cal.cq
    refine d.central.trans ?_
    rw [le_div_iff₀ (by positivity),mul_comm _ (2*cal.Cq),←mul_assoc]
    exact (mul_le_mul x.fit mn f.p_pos.le (by positivity)).trans (by rwa [mul_comm])
  · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np (ξ/5))
    linarith only [w,x.slow]
  have i := inner_pos cal c
  have p := mul_le_mul_of_nonneg_right (show tolerance cal C₇ ≤
    slope cal.c C₇ / (8*inner cal C₇) from min_le_right ..) q.le
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at p
  have a := mul_le_mul_of_nonneg_left (d.radius_le.trans d.small) i.le
  have b := mul_le_mul_of_nonneg_left d.off i.le
  linarith only [p,a,b,mul_pos sp q]

end
end CoulombR12.ScatteredPair
