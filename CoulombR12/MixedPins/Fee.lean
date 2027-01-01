import CoulombR12.MixedPins.AtZero

/-! On a section with clocks and the old root fixed, the full majorant is a function of just one pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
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
open Measured (Ready Live saving)
open Successive (rank Exterior list low)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

variable (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (pr : Proper q₀.order)
    {s₀ S : Finset (Ed q₀)} {Y₁ : Set (Ed q₀ → RoughPin)} {p₀ : Ed q₀ → RoughPin}
    {f : (Ed q₀ → RoughPin) → ℝ≥0∞} {c₁ : ℝ≥0∞}
    {wt : Ed q₀ → (Ed q₀ → RoughPin) → ℝ≥0∞}
    (home : q₀.order.z root = root) (away : Away α root)
    (vis : ∀ g ∈ Y₁, Live F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L S g z₁)
    (scope : Exterior (list q₀ U S) (low q₀ U S) m)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ} {U₁ : B₁.Pulses C n}
    {g₁ g₂ : Ed q₀ → RoughPin}
open Measured (times points anchor Data)

variable (loc : Placed B₁ q₀ root)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g₁) (points g₁ z₁) P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g₂) (points g₂ z₂) Q hn hc')

variable (reg : ExteriorBounds.Regime w cal₀ A)
    (lay : ForceTree.Layout Primitive.full P A B₁ U₁.H Subtype.val)
    (ch : ∀ j ∈ S, ¬tagged U q₀ j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁)

variable (each : ∀ g ∈ Y₁, ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g) (points g z₁) P hn hc ∧
    (∀ j ∈ S, ¬tagged U q₀ j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁) ∧
    ForceTree.Layout Primitive.full P A B₁ U₁.H Subtype.val)

def lifted (U₁ : B₁.Pulses C n) (α : Orientation q₀) (i : ℕ) (root : H.verts)
    (t₀ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (z : PhasePoint) (g : Ed q₀ → RoughPin) :=
  Short.lift U₁ (base U₁ α i root t₀ U Y₀ z g)

def fee (U₁ : B₁.Pulses C n) (α : Orientation q₀) (i : ℕ) (root : H.verts)
    (t₀ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (z : PhasePoint) (ζ : ℝ) (j : Ed q₀) (g : Ed q₀ → RoughPin) :=
  if tagged U q₀ j then (1 : ℝ≥0∞) else Inflate.major n ζ 1
    (Inflate.gap (lifted U₁ α i root t₀ U Y₀ z g) (fun _ => α.father j)
      (α.child j) (array α i t₀ U Y₀ g))

include home reg a₁ a₂ loc away lay ch pr in
theorem fee_eq (sub : s₀ ⊆ S) (t : ¬tagged U q₀ j₁)
    (order : ∀ j ∈ s₀, rank α root U j₁ ≤ rank α root U j)
    (v : agrees (tagged U q₀) s₀ p₀ g₁) (u : agrees (tagged U q₀) s₀ p₀ g₂) :
    fee U₁ α i root t₀ U Y₀ z₁ A.ζ j₁ g₁ = Inflate.major n A.ζ 1
      (Inflate.gap (lifted U₁ α i root t₀ U Y₀ z₁ g₂) (fun _ => α.father j₁) (α.child j₁)
        (update (array α i t₀ U Y₀ g₂) (α.child j₁) (g₁ j₁))) := by
  have f := fixed_base pr home away loc a₁ a₂ reg lay ch sub v u
  have r : array α i t₀ U Y₀ g₁ (α.child j₁) = g₁ j₁ := by
    rw [entry (loc.inj away),value,ite_eq_right (mt (a₁.real.pair_tag _) t)]
  rw [fee,ite_eq_right t,lifted,f]
  refine congrArg (Inflate.major n A.ζ 1) ?_
  refine (agree_gap (U:=lifted U₁ α i root t₀ U Y₀ z₁ g₂)
    (p:=array α i t₀ U Y₀ g₁) (q:=array α i t₀ U Y₀ g₂)
    (loc.branch away j₁) ?_).trans (by rw [r])
  intro x ne
  obtain ⟨j,m,rfl⟩ := changes pr a₁ a₂ v u x ne
  exact ⟨unlocked away loc a₁ reg lay ch j (sub m),loc.ordered away (order j m)⟩

end
end CoulombR12.MixedPins
