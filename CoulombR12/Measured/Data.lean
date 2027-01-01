import CoulombR12.Measured.Independent
import CoulombR12.Measured.Band

/-! The deterministic bounds and the original admissible time restrictions at a marked pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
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

open Cuts (exponent)

structure Frame (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d M ε D Z v C₀ : ℝ) (k b n : ℕ)
    (J₁ : Set PhasePoint) : Prop where
  scales : Scales.Tiny w ε
  regular : Uniform scales F cal₀ A Λ M (Outer.constant cal₀ A M) d D Z (exponent A) k n
  small : Small w cal₀ M D Z k (buffer w b) n
  limit : Cuts.Limit w cal₀ A (Restore.finalCost w F.base Z k (buffer w b) 8 (2*C₀)) n
  slots : Dates.Slots w Λ d
  bounds : Volume.Bounded F w cal₀ A Λ d M ε D Z n
  tiny : w.p.nu < A.ψ/10^8
  M₁ : 1 ≤ M
  width : 0 ≤ C₀
  lo : Scales.maximum w ≤ v
  hi : v ≤ 1/18
  safe : ∀ z ∈ J₁, ∃ K K' L D, J₁ ⊆ K ∧ Initial.Parent F K K' L D 1 n z

def Band (A : Graph.Settings) (M : ℝ) (q : Branch H) (U : Set (Sym2 (Fin n)))
    (v : Times q) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∀ j : Ed q, tagged U q j → ¬paired q j →
    v j ∈ Dates.band (edge H hn hc j.val) M ∩ Dates.domain A (edge H hn hc j.val)

/-- For every actual realization the marked times have the original band
restriction. Include it explicitly for restored bridges as well. -/
structure Data (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b i : ℕ)
    (J₁ : Set PhasePoint) (q : Branch H) (m : Coordinates.Range.Mode H) (o : Bool)
    (t₀ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (α : Orientation q) (root : H.verts) (use : Set (Ed q)) (L : Volume.Shell q)
    (v₁ : Times q) (y₁ : Phases (Ed q) × PhasePoint)
    (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  real : Realizes F w cal₀ A Λ β d M ε D Z k b i q m o v₁ t₀ U Y₀ P
  fit : Fits α use v₁ (scene q i v₁ t₀ U Y₀)
  rel : Related α root use v₁ (scene q i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁
  shell : Volume.OnShell L U hn hc
  band : Band A M q U v₁ hn hc
  initial : ∀ i, history P 0 i ∈ J₁

lemma restrict_band {b₀ : ℕ} (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (hi : J.slot = i)
    (h : t ∈ Dates.admitted F.base A w (labels hn hc) H k b₀ d M Z J hn)
    (read : ∀ j, tagged U q₀ j → ¬paired q₀ j → v₁ j = t (label q₀ j)) :
    Band A M q₀ U v₁ hn hc := by
  intro j tag out
  have a := h.1 _ (r₁.member j)
  have e := (r₁.tags hn hc j).mp tag
  have y := mt (r₁.pairs hn hc j).mpr out
  change Marks.marked F.base A.ψ (labels hn hc (label q₀ j)) at e
  change ¬Extraction.block F.base A w i (labels hn hc (label q₀ j)) at y
  rw [Dates.choices,hi,ite_eq_left e,ite_eq_right y] at a
  rw [read j tag out]
  exact a.1

end
end CoulombR12.Measured
