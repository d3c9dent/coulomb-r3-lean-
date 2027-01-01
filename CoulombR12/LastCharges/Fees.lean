import CoulombR12.LastCharges.Powers

/-! The two prices after exact cancellation of the inverse graph weight. Keep the reciprocal of the separate peak and only the second power loss there. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.LastCharges
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 FullMark
open Measured (loss Tight)
open Volume (constant separateFactor)
set_option synthInstance.maxSize 8192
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

def blockValue (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ v η N : ℝ) :=
  ENNReal.ofReal (2*amplifier w F cal M C₀ ^ 4 * N^η * N^blockExp A v)

def separateValue (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ v η N h : ℝ) :=
  ENNReal.ofReal (4*A.A/cal.lower * Volume.constant w F.base A *
    amplifier w F cal M C₀ ^ 2 * Real.log N ^ 4 * N^η * N^separateExp A v / h)

theorem block (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (M C₀ v η : ℝ) {Q : ℝ} (np : 0 < N) (qp : 0 < Q) :
    FullMark.inverse F.base A N Q *
      (ENNReal.ofReal (N * Volume.flat F.base A N Q) *
        ENNReal.ofReal (N^η * Q^2 * tol w F cal A M C₀ N v Q ^ 4)) =
      blockValue F w cal A M C₀ v η N := by
  rw [FullMark.inverse,Volume.flat,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity),blockValue, ← fourth A v np qp,tol]
  congr 1
  field_simp

theorem separate (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (M C₀ v η : ℝ) {Q h : ℝ} (hn : 3 ≤ N) (qp : 0 < Q) (hp : 0 < h) :
    FullMark.inverse F.base A N Q * (ENNReal.ofReal (separateFactor cal A N h) *
      (ENNReal.ofReal (Volume.constant w F.base A * Real.log N ^ 3) *
        ENNReal.ofReal (N^η * tol w F cal A M C₀ N v Q ^ 2))) =
      separateValue F w cal A M C₀ v η N h := by
  have np : 0 < N := by linarith
  have gt := log_pos_of_three_le hn
  have c : 0 ≤ Volume.constant w F.base A := zero_le_one.trans (le_max_left ..)
  have d := Volume.separate_pos cal A hn hp
  rw [FullMark.inverse,←ENNReal.ofReal_mul
    (show 0 ≤ Volume.constant w F.base A * Real.log N ^ 3 by positivity),
    ←ENNReal.ofReal_mul d.le,←ENNReal.ofReal_mul (by positivity),
    separateValue, ← square A v np qp,tol,separateFactor]
  congr 1
  have := cal.lp
  field_simp
  ring

end
end CoulombR12.LastCharges
