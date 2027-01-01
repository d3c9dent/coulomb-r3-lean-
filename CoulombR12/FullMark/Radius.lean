import CoulombR12.DatedPin.Paired
import CoulombR12.DatedPin.Separate
import CoulombR12.LaunchCost.Launch

/-! A tolerance for both ends of a mark with a displaced absolute parent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FullMark
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}
open Measured (Frame Data Ready tolerance multiplier flight anchor)
open MarkPins (enlarged)
open Returns (Weights Threshold Buffered returnCondition)
open FirstEquality (power power_plus power_le)

def amplifier (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (M C₀ : ℝ) :=
  max (multiplier w F cal M C₀) (growth F.toDensity *
    (flight w F.base + (flight w F.base + growth F.toDensity) + multiplier w F cal M C₀))

def tol (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ N v Q : ℝ) := amplifier w F cal M C₀ * cost A N v Q

lemma amp_lo (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (M C₀ : ℝ) : 1 ≤ amplifier w F cal M C₀ :=
  (Measured.lower w cal M C₀).trans (le_max_left ..)

variable (sc : Budget w A N v q₁)
include sc

lemma smaller (cal : Calibration F.base) (M C₀ : ℝ) :
    tolerance w F cal A M C₀ N v q₁ ≤ tol w F cal A M C₀ N v q₁ :=
  mul_le_mul_of_nonneg_right (le_max_left ..) sc.positive.le

lemma lo (cal : Calibration F.base) (M C₀ : ℝ) :
    cost A N v q₁ ≤ tol w F cal A M C₀ N v q₁ :=
  le_mul_of_one_le_left sc.positive.le (amp_lo w F cal M C₀)

lemma pos (cal : Calibration F.base) (M C₀ : ℝ) :
    0 < tol w F cal A M C₀ N v q₁ := sc.positive.trans_le (lo sc cal M C₀)

lemma slow (cal : Calibration F.base) (M C₀ : ℝ) (e : q₁ ≤ Marks.cutoff N A.ψ) :
    q₁ ≤ tol w F cal A M C₀ N v q₁ :=
  (le_mul_of_one_le_left sc.pos.le (Measured.size_lo w cal)).trans
    ((Measured.slower sc cal M C₀ e).trans (smaller sc cal M C₀))

lemma fits_radius (cal : Calibration F.base) (M C₀ : ℝ) :
    radius N q₁ ≤ tol w F cal A M C₀ N v q₁ := by
  apply le_trans _ (lo sc cal M C₀)
  simpa only [Marks.wide,Real.rpow_zero,mul_one] using sc.mono (x:=0)
    (by linarith only [sc.min,Cuts.ep A,Volume.top_pos w])

end
end CoulombR12.FullMark
