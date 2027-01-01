import CoulombR12.FullMark.Charge

/-! Exact elimination of the speed in the fourth and second powers of the last tolerance. -/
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

def blockExp (A : Graph.Settings) (v : ℝ) := -1+12*Cuts.exponent A+20*v

def separateExp (A : Graph.Settings) (v : ℝ) := -1+6*Cuts.exponent A+10*v

theorem square (A : Graph.Settings) (v : ℝ) {Q : ℝ} (np : 0 < N) (qp : 0 < Q) :
    Q * Successive.cost A N v Q ^ 2 = N^separateExp A v := by
  rw [Successive.cost,Initial.wide_sq np qp,mul_div_cancel₀ _ qp.ne',separateExp]
  ring_nf

theorem fourth (A : Graph.Settings) (v : ℝ) {Q : ℝ} (np : 0 < N) (qp : 0 < Q) :
    N * Successive.cost A N v Q ^ 4 * Q^2 = N^blockExp A v := by
  rw [show N * Successive.cost A N v Q ^ 4 * Q^2 =
    N * (Q * Successive.cost A N v Q ^ 2)^2 by ring,
    square A v np qp,← Real.rpow_mul_natCast np.le,
    show blockExp A v = 1+separateExp A v * ↑(2:ℕ) by
      unfold blockExp separateExp; push_cast; ring,
    Real.rpow_add np 1,Real.rpow_one]

end
end CoulombR12.LastCharges
