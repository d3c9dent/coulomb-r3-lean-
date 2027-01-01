import CoulombR12.ElasticEnergy.Speeds

/-! Changing the signed relative velocity leaves the mean fixed, with exact elastic matching when lengths agree. -/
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

open SignedFlight (first second)
open Returns (Seed scattering)
variable {U V : R3}

def seed (e : LocalEdge P) (s : ℝ) (U : R3) : Seed :=
  ((s,P.x e.left s),(SignedFlight.first P e s U).2,(SignedFlight.second P e s U).2)

lemma add (e : LocalEdge P) (s : ℝ) (V : R3) :
    (seed e s V).2.1 + (seed e s V).2.2 = P.v e.left s + P.v e.right s := by
  simp only [seed,SignedFlight.first,SignedFlight.second]
  module

lemma sub (e : LocalEdge P) (s : ℝ) (V : R3) :
    (seed e s V).2.1 - (seed e s V).2.2 = V := by
  simp only [seed,SignedFlight.first,SignedFlight.second,GroupSystem.vRel]
  module

lemma scatter (e : LocalEdge P) (s : ℝ) (n : ‖U‖ = ‖V‖) :
    scattering (seed e s U).2.1 (seed e s U).2.2 (seed e s V).2.1 (seed e s V).2.2 :=
  ⟨(add e s U).trans (add e s V).symm,by rwa [sub,sub]⟩

lemma variation (e : LocalEdge P) (s : ℝ) (U V : R3) :
    dist (SignedFlight.first P e s U) (SignedFlight.first P e s V) ≤ ‖U-V‖ ∧
      dist (SignedFlight.second P e s U) (SignedFlight.second P e s V) ≤ ‖U-V‖ := by
  have a : P.v e.left s+(1/2:ℝ) • (U-P.vRel e.left e.right s) -
      (P.v e.left s+(1/2:ℝ) • (V-P.vRel e.left e.right s)) = (1/2:ℝ) • (U-V) := by module
  have b : P.v e.right s-(1/2:ℝ) • (U-P.vRel e.left e.right s) -
      (P.v e.right s-(1/2:ℝ) • (V-P.vRel e.left e.right s)) = -((1/2:ℝ) • (U-V)) := by module
  rw [dist_eq_norm,dist_eq_norm,Prod.norm_def,Prod.norm_def]
  simp only [SignedFlight.first,SignedFlight.second,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,a,b,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (show (0:ℝ)<1/2 by norm_num),max_le_iff,and_self]
  exact ⟨norm_nonneg _,by linarith [norm_nonneg (U-V)]⟩

end
end CoulombR12.ElasticEnergy
