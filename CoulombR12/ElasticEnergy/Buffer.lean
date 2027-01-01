import CoulombR12.ElasticEnergy.Clip

/-! Initial weight survives the small adjustment of incoming velocity and the flight approximation. -/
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

def Buffer (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (p : ℝ) (n : ℕ) :=
  ∀ z ∈ Initial.inner F S n, ∀ y : PhasePoint, dist y z ≤ (growth F.toDensity+1)*p →
    S.s n / 2 ≤ W₀.θ y

lemma buffer (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (ap : 0 < α) :
    ∀ᶠ n : ℕ in atTop, Buffer F S ((n:ℝ)^(-α)) n := by
  obtain ⟨c,cp,u⟩ := S.layers (Initial.initial_compact F) 1
  filter_upwards [Flight.room F S cp ap (growth F.toDensity+1)] with n l z i y h
  have x := S.next_layer (j:=0) (c:=c)
    (show z ∈ S.layer (F.extended.f 0) n c 0 by rw [S.start_layer];exact i) (h.trans l)
  exact (u n 1 le_rfl _ x).1

lemma weight (buf : Buffer F S p n) (hs : s ∈ Icc 0 T) (init : history P 0 i ∈ Initial.inner F S n)
    {x y : PhasePoint} (a : dist y x ≤ p)
    (u : ‖history P 0 i-F.toDensity.move s 0 x‖ ≤ p) :
    S.s n / 2 ≤ W₀.θ (F.toDensity.move s 0 y) := by
  have m : dist (F.toDensity.move s 0 y) (F.toDensity.move s 0 x) ≤
      growth F.toDensity * dist y x :=
    (F.toDensity.move_lipschitz hs F.origin).dist_le_mul y x
  apply buf _ init
  rw [add_mul,one_mul]
  refine (dist_triangle _ (F.toDensity.move s 0 x) _).trans (add_le_add
    (m.trans (mul_le_mul_of_nonneg_left a (Returns.growth_pos _).le)) ?_)
  rw [dist_comm,dist_eq_norm]
  exact u

end
end CoulombR12.ElasticEnergy
