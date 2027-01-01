import CoulombR12.JumpScale.Slack

/-! The core window meets all comparison hypotheses at a high peak. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpScale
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
open CoreEstimate (Journey drift Input price speedCost heightCost)

open Marks (wide)
open CoreEstimate (Match inner debit)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ ξ ρ : ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

theorem setup (u : Small cal C₇ β τ P.N) (m : Match cal f) (tp : 0 < τ)
    (level : P.N^ξ ≤ f.Dscale) (l : 5*τ ≤ ξ) (qp : 0 < q) (x : f.Q ∈ Icc q (2*q))
    (low : P.N^(-(1/3:ℝ)) ≤ f.Q) (du : δ+2*τ ≤ 1/6)
    (date : s ∈ Icc 0 P.t₁) (central : P.r e.left e.right s ≤ C₇*f.p)
    (ran : TreeVolume.Ranges P B A β e.left e.right s) (ph : Actual B P)
    (sig : signal B e P.t₁ ≤ Marks.constant B β * Marks.raw P.N δ) :
    Input cal f β C₇ s (radius P.N q/q) (amount B β P.N δ q) := by
  have np := P.hN
  have nn : 1 ≤ P.N := by linarith [u.size]
  have z := ratio m nn level l u.theta
  have w := width nn qp x
  have c := f.pin_one date central
  have cp := zero_lt_one.trans_le c
  have sp := slope_pos cal.cp cp.le
  have rp := Marks.radius_pos np f.hQ
  have r := Marks.radius_pos np qp
  have g := Marks.const_pos B β
  have h : radius P.N f.Q ≤ amount B β P.N δ q :=
    (scaled nn qp x).1.trans (le_add_of_nonneg_left (by unfold Marks.raw;positivity))
  have hp := rp.trans_le h
  have cost := amount_small u qp x low du z
  have L := (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos np τ).le).trans cost
  have y : radius P.N q/q * P.N^τ ≤ 4 := by
    apply le_of_mul_le_mul_left _ f.hQ
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right w.2 (by positivity)).trans (by
      rw [mul_assoc,mul_comm f.Q];gcongr)
  have mn : f.p ≤ radius P.N f.Q := by
    rw [f.relations.1]
    exact div_le_self rp.le (Real.one_le_sqrt.mpr
      ((Real.one_le_rpow nn (by linarith : 0 ≤ ξ)).trans level))
  have lag := u.lag
  rw [←m.cell,div_le_iff₀ f.law.lp] at lag
  refine ⟨m,⟨date,central,?_,w.1⟩,ph,u.size,CoreEstimate.raw_bound ran,?_,?_,w.2,
    mn,h,sig.trans (le_add_of_nonneg_right r.le),?_⟩
  · apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np τ)
    linarith only [lag,y]
  · have cq := zero_lt_one.trans_le cal.cq
    refine central.trans ?_
    rw [le_div_iff₀ (by positivity),mul_comm _ (2*cal.Cq),←mul_assoc]
    exact (mul_le_mul u.fit mn f.p_pos.le (by positivity)).trans (by rwa [mul_comm])
  · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np τ)
    linarith only [y,u.slow]
  have b := u.bound
  rw [div_lt_iff₀ sp] at b
  have i := mul_lt_mul_of_pos_right b hp
  linarith only [i,mul_le_mul_of_nonneg_left cost sp.le]

end
end CoulombR12.JumpScale
