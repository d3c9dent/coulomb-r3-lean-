import CoulombR12.OrdinaryCost.Raw
import CoulombR12.PlainTree.Offer

/-! The core comparison uses the actual ratio between the comparison width and the speed shell. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PlainJump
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
open JumpScale (Fees Small amount width scaled ratio)
open JumpTest (height nextPeak center cap)
open OrdinaryCost (nearby)
open PinDensity (scaleP Reading)
open Returns (growth Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {cal₀ : Calibration F.base} {Λ : Finset ℝ} {d μ : ℝ}

lemma cost (u : Small cal C₇ β τ N) (qp : 0 < q) (qu : q ≤ 1)
    (dp : 0 ≤ δ) (r : δ+2*τ ≤ ρ) (tight : wide N ρ q ≤ q) :
    amount B β N δ q * N^τ ≤ q := by
  have nn : 1 ≤ N := by linarith [u.size]
  have np := zero_lt_one.trans_le nn
  have a := JumpScale.scale (B:=B) (β:=β) nn qp qu dp le_rfl
  have b := mul_le_mul_of_nonneg_right (by linarith [u.cost] : Marks.constant B β + 1 ≤ N^τ)
    (Marks.wide_pos (d:=δ) np qp).le
  apply (mul_le_mul_of_nonneg_right (a.trans b) (Real.rpow_pos_of_pos np τ).le).trans
  refine le_trans ?_ ((JumpScale.compare nn qp (le_refl q) r).trans tight)
  rw [wide,wide,Real.rpow_add np, two_mul, Real.rpow_add np τ]
  exact le_of_eq (by ring)

theorem setup (u : Small cal C₇ β τ P.N) (m : Match cal f) (_tp : 0 < τ)
    (level : P.N^ξ ≤ f.Dscale) (l : 5*τ ≤ ξ) (qp : 0 < q) (x : f.Q ∈ Icc q (2*q))
    (dp : 0 ≤ δ) (r₀ : δ+2*τ ≤ ρ) (tight : wide P.N ρ q ≤ q)
    (date : s ∈ Icc 0 P.t₁) (central : P.r e.left e.right s ≤ C₇*f.p)
    (ran : TreeVolume.Ranges P B A β e.left e.right s) (ph : Actual B P)
    (sig : signal B e P.t₁ ≤ Marks.constant B β * Marks.raw P.N δ) :
    Input cal f β C₇ s (radius P.N q/q) (amount B β P.N δ q) := by
  have np := P.hN
  have nn : 1 ≤ P.N := by linarith [u.size]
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
  have cost := (cost u qp (x.1.trans f.hQ1) dp r₀ tight).trans x.1
  have L := (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos np τ).le).trans cost
  have y : radius P.N q/q * P.N^τ ≤ 4 := by
    apply le_of_mul_le_mul_left _ f.hQ
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right w.2 (by positivity)).trans (by
      rw [mul_assoc,mul_comm f.Q];gcongr)
  have mn : f.p ≤ radius P.N f.Q := by
    rw [f.relations.1]
    exact div_le_self rp.le (Real.one_le_sqrt.mpr
      ((Real.one_le_rpow nn (by linarith [_tp] : 0 ≤ ξ)).trans level))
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
end CoulombR12.PlainJump
