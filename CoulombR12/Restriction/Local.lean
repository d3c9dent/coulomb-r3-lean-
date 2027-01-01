import CoulombR12.Restriction.Conditional
import CoulombR12.Restriction.Margins

/-! The inner integral keeps precisely the absolute phase and the designated relative pins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restriction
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

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open Measured (Ready Live saving)
open Successive (rank Exterior list low)
attribute [local irreducible] Density.move
variable {P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}


open FirstEquality (picture snap watch code picture_meas code_meas)
open TreeVolume (Config pack Cell)
open Volume (payment Admitted weak weakFactor)
variable {u : Times q₀ → H.verts → ℝ} {R R' : Set (State n × Times q₀)}
    {f : State n × Times q₀ → ℝ≥0∞} {g : Config (Ed q₀) → ℝ≥0∞}
    {τ : State n → ℝ} {Ω : State n → Ed q₀ → Measure ℝ} {y₀ : State n}
    {S : Finset (Ed q₀)} {J₂ : SimpleGraph H.verts}

open Measured (Data times points Band)
open scoped CoulombR12.Volume
open Volume (iid total clock)
variable {ask : GroupSystem n → Times q₀ → Prop} {c₁ : State n → ℝ≥0∞}
variable (src : Source F w cal₀ A Λ β d M ε D Z k b i J₁ q₀ m o u U Y₀ α use L τ Ω R ask)
    (env : Envelope F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f g)
open MixedPins (weakPrice totalPrice equal extCost graph paid room pathTime)
variable {D₀ : Finset (Ed q₀)} {L₀ ρ₁ : ℝ} {c₂ : ℝ≥0∞}
    {p₀ : Ed q₀ → RoughPin}
    {ν : Ed q₀ → Measure RoughPin} {h : Config (Ed q₀) → ℝ≥0∞} {B₂ : ℝ≥0∞}
open Volume (laws)
open TreeVolume (integrate)

structure Prepared (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d M ε D Z v C₀ C L₀ : ℝ) (k b n : ℕ)
    (J₁ : Set PhasePoint) : Prop where
  ready : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁
  delta : w.δ' ≤ w.p.deltaStar
  term : Graph.Terminal w D Z n
  ok : room w cal₀ A n
  lim : ForceTree.Limits F cal₀ w A Λ C M (pathTime w σ Z k b) (100*D) 2 n
  pay : paid w F A n L₀
  chart : ∀ β, Volume.Charts F w cal₀ A Λ β d M ε D Z k b n
  trace : Volume.TraceOK w F.base A n

structure Plan (F : FlowData a σ) (A : Graph.Settings)
    (q : Branch H) (m : Coordinates.Range.Mode H) (u : Times q → H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (α : Orientation q) (root : H.verts)
    (D₀ S : Finset (Ed q)) (J₂ : SimpleGraph H.verts)
    (ask : GroupSystem n → Times q → Prop) : Prop where
  pr : Proper q.order
  home : q.order.z root = root
  away : Away α root
  scope : Exterior (list q U S) (low q U S) m
  dis : Disjoint D₀ S
  fx : Fixed S u
  sector : Sector F A q U D₀ S J₂ ask
  mu : Measurable u

def localCost (ν : Ed q₀ → Measure RoughPin) (D₀ : Finset (Ed q₀))
    (h : Config (Ed q₀) → ℝ≥0∞) :=
  ∫⁻ z, lmarginal ν D₀ (fun q => h (q,z)) 0

def outside (ν : Ed q₀ → Measure RoughPin) (U : Set (Sym2 (Fin n)))
    (D₀ S : Finset (Ed q₀)) (L₀ : ℝ) :=
  extCost q₀ U S L₀ * mass ν (D₀ᶜ \ S)

def Majorant (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b i : ℕ)
    (J₁ : Set PhasePoint) (q : Branch H) (m : Coordinates.Range.Mode H) (o : Bool)
    (u : Times q → H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (α : Orientation q) (root : H.verts) (use : Set (Ed q)) (L : Volume.Shell q)
    (ask : GroupSystem n → Times q → Prop) (f : State n × Times q → ℝ≥0∞)
    (D₀ : Finset (Ed q)) (h : Config (Ed q) → ℝ≥0∞) :=
  ∀ p z, Internal F w cal₀ A Λ β d M ε D Z v k b i J₁ q m o u U Y₀ α root use L ask f
    D₀ D₀ᶜ p z 1 (h (p,z))

end
end CoulombR12.Restriction
