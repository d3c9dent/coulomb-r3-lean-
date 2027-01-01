import CoulombR12.ElasticEnergy.Seed

/-! Both velocity pairs lie strictly within a fixed launch box, independently of n. -/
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

open Returns (Seed)
variable {U V : R3}

def bound (B : VlasovBackground) (β : ℝ) (cal : Calibration B) :=
  4*TreeVolume.spanR B β + speedCost cal β + 1

lemma positive (B : VlasovBackground) (β : ℝ) (cal : Calibration B) : 0 < bound B β cal := by
  unfold bound speedCost
  have h := (TreeVolume.boundsR B β).1
  have t := zero_lt_one.trans_le h
  positivity

def inside (R : ℝ) (z : Seed) :=
  ‖z.1.2‖ < R ∧ ‖z.2.1‖ < R ∧ ‖z.2.2‖ < R

lemma size (cal : Calibration B)
    (r : TreeVolume.Ranges P B A β e.left e.right s) (v : ‖V‖ ≤ speedCost cal β) :
    inside (bound B β cal) (seed e s V) := by
  have x : ‖P.x e.left s‖ ≤ TreeVolume.spanR B β := (le_max_left ..).trans r.root
  have z : ‖P.v e.left s‖ ≤ TreeVolume.spanR B β := (le_max_right ..).trans r.root
  have y : ‖P.vRel e.left e.right s‖ ≤ TreeVolume.spanR B β := r.phase.2.2
  have w : ‖P.v e.right s‖ ≤ TreeVolume.spanR B β + TreeVolume.spanR B β :=
    (norm_le_norm_sub_add (P.v e.right s) (P.v e.left s)).trans
      (add_le_add (by rw [norm_sub_rev];exact y) z)
  have p := (TreeVolume.boundsR B β).1
  have c : 0 ≤ speedCost cal β := (norm_nonneg V).trans v
  have m : ‖(1/2:ℝ) • (V-P.vRel e.left e.right s)‖ ≤
      speedCost cal β + TreeVolume.spanR B β := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      ((norm_sub_le ..).trans (add_le_add v y))
  unfold inside seed SignedFlight.first SignedFlight.second bound
  dsimp only
  refine ⟨by linarith only [p,c,x],(norm_add_le ..).trans_lt ?_,(norm_sub_le ..).trans_lt ?_⟩
  · linarith only [p,m,z]
  linarith only [p,m,w]

end
end CoulombR12.ElasticEnergy
