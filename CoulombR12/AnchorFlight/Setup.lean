import CoulombR12.AnchorFlight.Transport

/-! The measured relative phase is unsheared before initialization. The sign is determined by the previous choice of tree root. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

open VelocityTest Restoration
open Anchor.Frame (cascadeOnInterval cascade_geOnInterval smooth_boundedOnInterval)
variable [Fintype V] [DecidableEq V] [Fintype I]
    {p : I → RoughPin} {φ : V → Fin n} {U : RoughSpatialField}
    {X : ℝ → Pair} {H₁ D₁ : ℝ} {f : Anchor.Frame G I}

def date (f : Anchor.Frame G I) (p : I → RoughPin) := pin (p f.slot).1

def accurate (f : Anchor.Frame G I) (P : GroupSystem n)
    (φ : V → Fin n) (p : I → RoughPin) :=
  (p f.slot).2 = actual P (φ (f.old f.slot)) (p f.slot).1 -
    actual P (φ (f.before (f.old f.slot))) (p f.slot).1

structure Setup (w : Coordinates.Range) (B : CoulombR12.IntervalBackground)
    (A Z χ μ : ℝ) (P : GroupSystem n) (e : LocalEdge P)
    (f : Anchor.Frame G I) (φ : V → Fin n) (p : I → RoughPin) : Prop where
  data : Data w B A χ P
  large : P.N^μ ≤ bulkWeight P B.T A e.left e.right
  left : φ f.left = e.left
  right : φ f.right = e.right
  small₁ : light B A χ P e.left e.right
  small₂ : light B A χ P e.right e.left
  free : ∀ y, f.free y → unfixed B A χ P (φ y)
  bounded : ∀ y t, t ∈ Icc 0 P.t₁ → ‖history P t (φ y)‖ ≤ Z
  anchor : accurate f P φ p
  close : f.PinsCloseOnInterval B P φ p (2*R (2*χ) n)

def motion (f : Anchor.Frame G I) (cal : Calibration B.toVlasovBackground)
    (Z : ℝ) (n : ℕ) (p : I → RoughPin) (z : PhasePoint) :=
  followOnInterval B n (cap cal Z) (date f p) (f.fast (p f.slot) z)

variable (a : Setup w B A Z χ μ P e f φ p)

lemma Setup.correct (a : Setup w B A Z χ μ P e f φ p) (z : PhasePoint) :
    f.fast (p f.slot) z =
      (z,z+(history P (date f p) e.right - history P (date f p) e.left)) := by
  have eq := f.orient f.slot (fun y => history P (date f p) (φ y))
  rw [f.out_slot.1,f.out_slot.2,a.left,a.right] at eq
  have h := a.anchor
  unfold accurate actual at h
  rw [←cast_sub] at h
  rw [Anchor.Frame.fast,h,Anchor.undo]
  exact congrArg (fun u => (z,z+u)) eq

lemma Setup.start (a : Setup w B A Z χ μ P e f φ p)
    (i : ‖z-history P (date f p) e.left‖ ≤ R (2*χ) n) :
    ‖f.fast (p f.slot) z - recorded P e.left e.right (date f p)‖ ≤ R (2*χ) n ∧
    Anchor.sep (f.fast (p f.slot) z) = Anchor.sep (recorded P e.left e.right (date f p)) := by
  rw [a.correct]
  constructor
  · refine max_le i ?_
    change ‖z+(history P (date f p) e.right-history P (date f p) e.left) -
      history P (date f p) e.right‖ ≤ _
    rw [show z+(history P (date f p) e.right-history P (date f p) e.left) -
      history P (date f p) e.right = z - history P (date f p) e.left by abel]
    exact i
  simp only [Anchor.sep,Anchor.recorded,Prod.fst_add,Prod.fst_sub]
  abel

omit [Fintype I] in
lemma Setup.source (a : Setup w B A Z χ μ P e f φ p) (hs : s ∈ Icc 0 P.t₁) :
    ‖recorded P e.left e.right s‖ ≤ Z := by
  rw [←a.left,←a.right]
  exact max_le (a.bounded _ _ hs) (a.bounded _ _ hs)

end
end CoulombR12.AnchorFlight
