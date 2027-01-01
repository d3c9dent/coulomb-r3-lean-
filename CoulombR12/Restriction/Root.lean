import CoulombR12.Restriction.Source

/-! A bounded root and a strict approximation on the common fibre. -/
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
def ball (w : Coordinates.Range) (B : VlasovBackground) :=
  Metric.closedBall (0 : PhasePoint) (TreeVolume.spanR B w.β)
def rootMax (w : Coordinates.Range) (B : VlasovBackground) := max 1 (volume (ball w B))

lemma rootMax_fin (w : Coordinates.Range) (B : VlasovBackground) :
    rootMax w B ≠ ⊤ :=
  (max_lt (by simp) ((isCompact_closedBall _ _).measure_lt_top)).ne

lemma realized_root (bound : Volume.Bounded F w cal₀ A Λ d M ε D Z n) (hn : 3 ≤ n)
    (r : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P) (x : H.verts) :
    history P ((scene q₀ i v₁ t₀ U Y₀).L.anchor x) x.val ∈ ball w F.base := by
  let j : Fin n := if x.val = ⟨0,by omega⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have e : x.val ≠ j := by
    unfold j
    split
    · rename_i eq; rw [eq]; simp [Fin.ext_iff]
    assumption
  obtain ⟨_,_,_,u,_⟩ := r.pay
  rw [ball,Metric.mem_closedBall,dist_zero_right]
  exact (bound u _ _ e _ ⟨le_max_right ..,r.fits _⟩).root

include env in
lemma Envelope.witness {p : Ed q₀ → RoughPin} {z : PhasePoint} {c : ℝ≥0∞}
    (lt : c < g (p,z)) :
    ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
      Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o (u (times p)) U Y₀ α root use L
        (times p) (points p z) P hn hc ∧ ask P (times p) ∧
      c < weak F.base A q₀ U hn hc * f (history P 0,times p) := by
  by_contra! h
  exact lt.not_ge (env p z c (fun P hn hc d e => h P hn hc d e))

include env in
lemma Envelope.in_ball (bound : Volume.Bounded F w cal₀ A Λ d M ε D Z n)
    {p : Ed q₀ → RoughPin} {z : PhasePoint} (nz : g (p,z) ≠ 0) :
    z ∈ ball w F.base := by
  obtain ⟨_,hn,_,r,_⟩ := env.witness (pos_iff_ne_zero.mpr nz)
  have e := realized_root bound hn r.real root
  rw [← r.rel.root] at e
  exact e

end
end CoulombR12.Restriction
