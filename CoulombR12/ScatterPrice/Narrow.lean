import CoulombR12.ScatterPrice.Box

/-! Small deflection or small speed on the actual data gives a captured sample on one side. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatterPrice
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

def small (cal : Calibration B) (M : ℝ) := ScatteredPair.tolerance cal (center cal M)
def c₂ (F : FlowData a T) (cal : Calibration F.base) (β M c : ℝ) :=
  threshold F cal β (center cal M) c

lemma small_pos (cal : Calibration B) (M : ℝ) : 0 < small cal M :=
  ScatteredPair.tolerance_pos cal (center_one ..) B.hT

lemma c₂_pos (F : FlowData a T) (cal : Calibration F.base) (β M : ℝ)
    (cp : 0 < c) : 0 < c₂ F cal β M c :=
  LaunchReading.threshold_pos F cal β (center_one ..) cp

def window (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (n : ℕ) (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M c q r D : ℝ) := tests F S n cal w.β (center cal M) c M A.Tbar q r D

theorem Data.captured (d : Data F S cal₀ w A₁ M q h r D f y₀) (cp : 0 < c)
    (qp : 0 < q) (hp : 0 < h) (mp : 0 ≤ M) (dp : 0 ≤ D) (xp : 0 < ξ)
    (large : ScatteredPair.Large cal₀ w.β (center cal₀ M) ξ n)
    (level : (n:ℝ)^ξ ≤ h) (narrow : r+D ≤ small cal₀ M*q)
    (weak : Weak f (c₂ F cal₀ w.β M c) (S.s n))
    (test : ComparisonVisit.Trigger F cal₀ w.β (center cal₀ M) f (pin y₀.2.1) r D) :
    ∃ k, ScatteringPin.Captured F (center cal₀ M*scaleP n q h) n k
      (window F S n cal₀ w A₁ M c q r D) y₀ := by
  have np : 0 < (n:ℝ) := d.number ▸ P.hN
  have nn : 1 ≤ (n:ℝ) := by linarith [large.funds.size]
  have pl := level.trans d.heights.1
  have z := (Real.one_le_rpow nn xp.le).trans pl
  have i := narrow.trans (mul_le_mul_of_nonneg_left d.speeds.1 (small_pos cal₀ M).le)
  have pr := (Marks.radius_pos P.hN f.hQ).trans_le d.floor
  have l : ScatteredPair.Pin cal₀ f w.β (center cal₀ M) ξ (pin y₀.2.1) r D :=
    ⟨d.toMatch,d.actual,d.date,d.position,CoreEstimate.raw_bound d.ranges,
      by rw [d.number];exact pl,d.floor,(le_add_of_nonneg_right dp).trans i,d.ext,dp,
      (le_add_of_nonneg_left pr.le).trans i⟩
  rw [←d.number] at large
  obtain ⟨k,g⟩ := LaunchReading.admits_any large xp l cp qp d.speeds d.time mp (d.early qp mp z)
    d.init weak test
  have b := d.min_shift qp hp
  refine ⟨k,⟨norm_pos_iff.mp ((half_pos (PinDensity.scale_pos np qp hp)).trans_le b.1),
    b.2.1,?_⟩⟩
  have j := LaunchReading.exact_record (ScatteredPair.setup large xp l) d.time.2 d.diff k
  rw [d.number] at j
  have a : (history P (max y₀.2.1 0) e.left,y₀.2) = y₀ := Prod.ext d.root.symm rfl
  rw [a] at j
  rw [j]
  exact g

end
end CoulombR12.ScatterPrice
