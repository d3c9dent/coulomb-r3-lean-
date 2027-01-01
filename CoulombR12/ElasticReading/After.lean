import CoulombR12.ElasticReading.Admissible

/-! Late central times are captured by the exactly energy-matched seed pair. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ElasticReading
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
open CoreEstimate (Input Journey Match speedCost debit)
open Scattering (halfCore)
open ScatteredPair (Wside highPin tailCost driftCost)
open Returns (growth growth_pos Threshold Weights)
open JumpReading (lift)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
  {x y : PhasePoint} {η L₁ c₁ ρ E : ℝ}
variable {k : Bool}
variable {ξ : ℝ}
open PinMoment (pin)
open TreeVolume (pre scale infR spanR boundsR)
open PinDensity (scaleP)
open KeplerVolume (Sample)
open LaunchReading (threshold Weak tests enlargement rate)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {Y : Set Sample} {y₀ : Sample}
open ElasticEnergy (bound seed inside Buffer)
open Returns (Seed)
open ScatterPrice (Data center center_one small c₂)
variable {α τ d ψ ω γ : ℝ} {Λ : Finset ℝ}

def After (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (n : ℕ)
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M q h r D : ℝ) (y : Sample) :=
  ∃ (P : GroupSystem n) (e : LocalEdge P) (f : Profile P e.left e.right),
    Data F S cal w A M q h r D f y ∧ f.ss ≤ 1 ∧ halfCore P.N f.Q ≤ y.2.1 ∧
    ∃ t ∈ Icc 0 P.t₁, f.lag/2 ≤ |t-y.2.1| ∧ P.r e.left e.right t ≤ r

lemma After.carries (v : After F S n cal₀ w A₁ M q h r D y₀) :
    ScatterPrice.Carries F S n cal₀ w A₁ M q h r D y₀ := by
  obtain ⟨P,e,f,d,_⟩ := v
  exact ⟨P,e,f,d⟩

theorem After.capture (v : After F S n cal₀ w A₁ M q h r D y₀)
    (qp : 0 < q) (hp : 0 < h) (dp : 0 ≤ D)
    (large : ScatteredPair.Large cal₀ w.β (center cal₀ M) (1/2) n)
    (level : (n:ℝ)^(1/2:ℝ) ≤ h) (narrow : r+D ≤ small cal₀ M*q)
    (buf : Buffer F S p n) (pay : ScatteredPair.price F cal₀ w.β (center cal₀ M)*(r+D) ≤ p) :
    ∃ k, ScatteringPin.Captured F (center cal₀ M*scaleP n q h) n k
      (allow F S n cal₀ w.β p) y₀ := by
  obtain ⟨P,e,f,d,ss,hs,t,ht,far,hit⟩ := v
  have np : 0 < (n:ℝ) := d.number ▸ P.hN
  have qp' := f.hQ
  have i := narrow.trans (mul_le_mul_of_nonneg_left d.speeds.1
    (ScatterPrice.small_pos cal₀ M).le)
  have pr := (Marks.radius_pos P.hN f.hQ).trans_le d.floor
  have l : ScatteredPair.Pin cal₀ f w.β (center cal₀ M) (1/2) (pin y₀.2.1) r D :=
    ⟨d.toMatch,d.actual,d.date,d.position,CoreEstimate.raw_bound d.ranges,
      by rw [d.number];exact level.trans d.heights.1,d.floor,
      (le_add_of_nonneg_right dp).trans i,d.ext,dp,(le_add_of_nonneg_left pr.le).trans i⟩
  rw [←d.number] at large
  have sp : 0 ≤ y₀.2.1 := le_trans
    (by unfold halfCore effective;positivity [P.hN]) hs
  have eq : pin y₀.2.1 = y₀.2.1 := max_eq_left sp
  have g := accepts l large (by norm_num) buf ss (hs.trans_eq eq.symm) d.init pay d.ranges
    ht (by rwa [eq]) hit
  have b := d.min_shift qp hp
  refine ⟨ScatteredPair.side (pin y₀.2.1) t,
    ⟨norm_pos_iff.mp ((half_pos (PinDensity.scale_pos np qp hp)).trans_le b.1),b.2.1,?_⟩⟩
  have j := LaunchReading.exact_record (ScatteredPair.setup large (by norm_num) l) d.time.2
    d.diff (ScatteredPair.side (pin y₀.2.1) t)
  rw [d.number] at j
  have a : (history P (max y₀.2.1 0) e.left,y₀.2) = y₀ := Prod.ext d.root.symm rfl
  rw [a] at j
  rw [j]
  rw [eq] at g ⊢
  exact g

end
end CoulombR12.ElasticReading
