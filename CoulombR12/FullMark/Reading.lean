import CoulombR12.FullMark.Buffer
import CoulombR12.FullMark.AloneCost
import CoulombR12.FullMark.Packed

/-! A witnessing history projected to one absolute phase and one marked measurement. -/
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

open Measured (loss Tight)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)} {c₀ : ℝ}

structure Prices (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ v η : ℝ) (n : ℕ) (J₁ : Set PhasePoint) : Prop where
  volume : Bounds F w cal A M C₀ v η n J₁
  pair : PairCost F w cal A M C₀ v η n
  alone : AloneCost F w cal A M C₀ v η n

theorem prices (w : Coordinates.Range) (cal : Calibration F.base) (C₀ : ℝ)
    (S₀ : Threshold W₀ (Initial.law F.extended)) (h : returnCondition W₀ F.toDensity)
    (small : Tight F.base A v) (mp : 0 ≤ M) (vp : 0 ≤ v) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ J₁ : Set PhasePoint, J₁ ⊆ Initial.inner F S₀ n →
      Prices F w cal A M C₀ v η n J₁ := by
  filter_upwards [bounds w cal C₀ S₀ h small mp he,
    tendsto_natCast_atTop_atTop.eventually (pair_cost w F cal A M C₀ v he),
    tendsto_natCast_atTop_atTop.eventually (alone_cost w F cal A M C₀ vp he)]
    with n g l m J₁ j
  exact ⟨g J₁ j,l,m⟩

def Reading (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b i : ℕ) (J₁ : Set PhasePoint)
    (q : Branch H) (m : Coordinates.Range.Mode H) (o : Bool) (t₀ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts)) (α : Orientation q) (root : H.verts)
    (use : Set (Ed q)) (L : Volume.Shell q) (j : Ed q) (s : ℝ) (x : PhasePoint × RoughPin) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (v₁ : Times q) (y₁ : Phases (Ed q) × PhasePoint),
    Data F w cal A Λ β d M ε D Z v k b i J₁ q m o t₀ U Y₀ α root use L v₁ y₁ P hn hc ∧
    x.1 ∈ closedBall (history P 0 (α.father j)) (boxScaleP0 n v) ∧
    x.2 = (v₁ j,y₁.1 j) ∧ (paired q j → anchor α i v₁ t₀ U Y₀ j = s)

end
end CoulombR12.FullMark
