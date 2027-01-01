import CoulombR12.ElasticEnergy.Length

/-! At full core width radial separation bounds the residual Kepler potential by a constant times the inverse square root of N. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticEnergy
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
open CoreEstimate (Motion)
variable {K' : KeplerSolution} {α r₁ r₂ : ℝ}
    (d₁ : Input cal₀ f β C₇ s H G)
    (m₁ : Motion F.base cal₀ f s β K)
    (m₂ : Motion F.base cal₀ f s β K')
    (hb : b ∈ Icc 0 P.t₁) (db : |b-s| = H)

include d₁ m₁ hb db in
lemma lower :
    slope cal₀.c C₇/2*radius P.N f.Q ≤ ‖K.z b‖ := by
  obtain ⟨Y,l⟩ := CoreEstimate.extract d₁.actual d₁.signal_le d₁.gp.le
  have a := (CoreEstimate.close d₁ l m₁ hb db.le).1 b right_mem_uIcc
  have r := d₁.toCenter.near hb db.ge
    (db.le.trans (d₁.small.trans (half_le_self f.law.lp.le)))
  rw [d₁.lower] at r
  have y : P.r e.left e.right b ≤ ‖(P.x e.left b-P.x e.right b)-K.z b‖+‖K.z b‖ :=
    norm_le_norm_sub_add ..
  linarith only [a,r,y]

lemma potential (np : 0 < N) (qp : 0 < Q) (qu : Q ≤ 1)
    (cp : 0 < c) (z : c/2*radius N Q ≤ r) :
    2 / (N*r) ≤ 4/c * N^(-(1/2:ℝ)) := by
  have j : N^(-(1/2:ℝ)) ≤ radius N Q := by
    rw [Real.rpow_neg np.le,←Real.sqrt_eq_rpow]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr qp)).mpr
      (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr qu))
  have k := (mul_le_mul_of_nonneg_left j (half_pos cp).le).trans z
  have x : N^(-(1/2:ℝ)) * N^(-(1/2:ℝ)) = N⁻¹ := by
    rw [←Real.rpow_add np,show -(1/2:ℝ)+-(1/2:ℝ) = -1 by norm_num,Real.rpow_neg_one]
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left k np.le)).trans_eq ?_
  field_simp
  nlinarith only [congrArg (fun u => N*u) x,mul_inv_cancel₀ np.ne']

include d₁ m₁ hb db in
lemma price_bound :
    2 / (K.N * ‖K.z b‖) ≤ 4/slope cal₀.c C₇ * P.N^(-(1/2:ℝ)) := by
  rw [m₁.count]
  exact potential P.hN f.hQ f.hQ1 d₁.cp (lower d₁ m₁ hb db)

end
end CoulombR12.ElasticEnergy
