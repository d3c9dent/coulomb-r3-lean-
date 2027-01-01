import CoulombR12.Restriction.Identify
import CoulombR12.Restriction.Supremum

/-! Actual histories in a source event and the universal bound used on their measured image. -/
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

def Source (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b i : ℕ)
    (J₁ : Set PhasePoint) (q : Branch H) (m : Coordinates.Range.Mode H) (o : Bool)
    (u : Times q → H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (α : Orientation q) (use : Set (Ed q)) (L : Volume.Shell q)
    (τ : State n → ℝ) (Ω : State n → Ed q → Measure ℝ)
    (R : Set (State n × Times q)) (ask : GroupSystem n → Times q → Prop) :=
  ∀ y t, (y,t) ∈ R → ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    history P 0 = y ∧ τ y = P.t₁ ∧
    Realizes F w cal₀ A Λ β d M ε D Z k b i q m o t (u t) U Y₀ P ∧
    Fits α use t (scene q i t (u t) U Y₀) ∧ Volume.Actual F.base A w i M q Ω hn hc ∧
    Volume.OnShell L U hn hc ∧ Band A M q U t hn hc ∧ (∀ j, history P 0 j ∈ J₁) ∧ ask P t

def Envelope (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b i : ℕ)
    (J₁ : Set PhasePoint) (q : Branch H) (m : Coordinates.Range.Mode H) (o : Bool)
    (u : Times q → H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (α : Orientation q) (root : H.verts) (use : Set (Ed q)) (L : Volume.Shell q)
    (ask : GroupSystem n → Times q → Prop) (f : State n × Times q → ℝ≥0∞)
    (g : Config (Ed q) → ℝ≥0∞) :=
  ∀ p z c, (∀ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q m o (u (times p)) U Y₀ α root use L
      (times p) (points p z) P hn hc → ask P (times p) →
      weak F.base A q U hn hc * f (history P 0,times p) ≤ c) → g (p,z) ≤ c

theorem total_congr {B : VlasovBackground}
    (h : ∀ᵐ z ∂(iid B (Fin n)).prod (Measure.pi (clock q₀)), z ∈ R → z ∈ R')
    (sub : R' ⊆ R) (f : State n × Times q₀ → ℝ≥0∞) :
    total B (clock q₀) R f = total B (clock q₀) R' f := by
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod h] with y d
  apply lintegral_congr_ae
  filter_upwards [d] with t l
  by_cases a : (y,t) ∈ R
  · rw [indicator_of_mem a,indicator_of_mem (l a)]
  rw [indicator_of_notMem a,indicator_of_notMem (mt (@sub (y,t)) a)]

variable (src : Source F w cal₀ A Λ β d M ε D Z k b i J₁ q₀ m o u U Y₀ α use L τ Ω R ask)
include src in
lemma Source.trivial (root : H.verts) (v : ℝ) (f : State n × Times q₀ → ℝ≥0∞) :
    Admitted F w cal₀ A Λ β d M ε D Z v k b i q₀ m o α root use u U Y₀ L τ Ω R f (fun _ => ⊤) := by
  intro y t h
  obtain ⟨P,l,r,e,j,a,b,c,g,_⟩ := src y t h
  exact ⟨P,l,r,e,j,a,b,c,g,fun _ _ => le_top⟩

end
end CoulombR12.Restriction
