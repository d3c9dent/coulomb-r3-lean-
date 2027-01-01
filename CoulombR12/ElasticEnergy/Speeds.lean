import CoulombR12.ElasticEnergy.Endpoint

/-! Match the lengths of the velocity differences by energy conservation, without choosing a common Kepler solution. -/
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

lemma to_length (x y : R3) : ∃ z : R3, ‖z‖ = ‖y‖ ∧ ‖z-x‖ = |‖y‖-‖x‖| := by
  by_cases h : x = 0
  · exact ⟨y,rfl,by simp [h]⟩
  have p := norm_pos_iff.mpr h
  refine ⟨(‖y‖/‖x‖) • x,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ p.ne']
  rw [show (‖y‖/‖x‖) • x-x = (‖y‖/‖x‖-1) • x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,
    show ‖y‖ - ‖x‖ = (‖y‖ / ‖x‖ - 1) * ‖x‖ by
      rw [sub_mul,div_mul_cancel₀ _ p.ne',one_mul],abs_mul,abs_norm]

lemma discrepancy (xp : 0 ≤ r) (yp : 0 ≤ t) (a : 0 ≤ r₁) (b : 0 ≤ r₂)
    (z : (1/2:ℝ)*r^2+r₁ = 1/2*t^2+r₂) (p : 0 ≤ u) (h : 2*(r₁+r₂) ≤ u^2) :
    |r-t| ≤ u := by
  apply le_of_sq_le_sq _ p
  rw [sq_abs]
  rcases le_total r t with v|v
  · nlinarith only [z,h,b,mul_nonneg xp (sub_nonneg.mpr v)]
  nlinarith only [z,h,a,mul_nonneg yp (sub_nonneg.mpr v)]

include d₁ m₁ m₂ hb db in
theorem speeds (ht : t ∈ Icc 0 P.t₁) (dt : |t-s| = H)
    (c : 16/slope cal₀.c C₇ ≤ P.N^τ) (lim : τ+4*α ≤ 1/2) :
    |‖K.v b‖-‖K'.v t‖| ≤ P.N^(-2*α) := by
  have sub (L : KeplerSolution) (l : L.T = F.base.T) : Icc 0 P.t₁ ⊆ Icc 0 L.T :=
    Icc_subset_Icc_right (d₁.actual.stop.trans_eq l.symm)
  have a := sub _ m₁.total
  have g := sub _ m₂.total
  have eq : K.energy b = K'.energy t := by
    rw [K.energy_const (a d₁.date) (a hb), K'.energy_const (g d₁.date) (g ht),
      KeplerSolution.energy,KeplerSolution.energy,m₁.anchor,m₁.speed,m₁.count,
      m₂.anchor,m₂.speed,m₂.count]
  have np := P.hN
  apply discrepancy (norm_nonneg _) (norm_nonneg _) (by positivity [K.hN])
    (by positivity [K'.hN]) eq (by positivity)
  have r := price_bound d₁ m₁ hb db
  have u := price_bound d₁ m₂ ht dt
  rw [←Real.rpow_mul_natCast np.le]
  have nn : 1 ≤ P.N := by linarith [d₁.size]
  have x := mul_le_mul_of_nonneg_right c (Real.rpow_pos_of_pos np (-(1/2:ℝ))).le
  rw [←Real.rpow_add np] at x
  refine le_trans ?_ (x.trans (Real.rpow_le_rpow_of_exponent_le nn (by push_cast;linarith)))
  exact (mul_le_mul_of_nonneg_left (add_le_add r u) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end
end CoulombR12.ElasticEnergy
