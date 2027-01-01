import CoulombR12.ElasticEnergy.Launch

/-! The two signed velocity updates from a positive central pin produce the precise scattering seed. -/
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

open ElasticVolume (Admits)
open TreeVolume (pre)
variable {y : KeplerVolume.Sample} {U : Set Returns.Seed} {V : R3} {D₀ : ℝ → ℝ}
    (root : y.1 = history P s e.left) (atTime : y.2.1 = s)
    (rel : (pre y.2).2 = history P s e.right-history P s e.left)

include root atTime rel in
lemma output : ElasticVolume.output y (-V) = seed e s V := by
  have l : y.2.2.2 = P.v e.right s - P.v e.left s := congrArg Prod.snd rel
  unfold ElasticVolume.output ElasticVolume.launch seed SignedFlight.first SignedFlight.second
  dsimp only
  rw [root,l,atTime]
  change ((s,P.x e.left s),P.v e.left s + (1/2:ℝ) • (P.v e.right s-P.v e.left s) +
     (-(1/2:ℝ)) • -V,-V + (P.v e.left s + (1/2:ℝ) • (P.v e.right s-P.v e.left s) +
       (-(1/2:ℝ)) • -V)) = _
  congr 2
  all_goals unfold GroupSystem.vRel; module

include d₁ hb root atTime rel in
lemma read (jr : Journey F cal₀ f C₇ β G s b t K) (time : b = s+D₀ s)
    (pin : heightCost cal₀ C₇ * Real.log P.N * f.p ≤ p) (hit : seed e s (K.v b) ∈ U) :
    Admits P.N D₀ p U y := by
  have sub : Icc 0 P.t₁ ⊆ Icc 0 K.T := Icc_subset_Icc_right (d₁.actual.stop.trans_eq jr.total.symm)
  unfold Admits
  dsimp only
  rw [atTime,←time]
  refine ⟨SignedFlight.reverse K,jr.count,sub d₁.date,sub hb,?_,?_,?_⟩
  · rw [rel]
    apply Prod.ext
    · change -K.z s = P.x e.right s-P.x e.left s
      rw [jr.anchor,neg_sub]
    change -K.v s = P.v e.right s-P.v e.left s
    rw [jr.speed,GroupSystem.vRel,neg_sub]
  · change ‖-K.z b-D₀ s • -K.v b‖ ≤ p
    rw [show D₀ s = b-s by rw [time,add_sub_cancel_left],smul_neg,neg_sub_neg,norm_sub_rev]
    exact jr.intercept.trans pin
  change ElasticVolume.output y (-K.v b) ∈ U
  rw [output root atTime rel];exact hit

end
end CoulombR12.ElasticEnergy
