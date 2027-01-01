import CoulombR12.MixedPins.Charges
import CoulombR12.Measured.Section

/-! Uniform tagged sections on every suffix of a tree, in both ordering modes. -/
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

lemma shrink (sub : s₀ ⊆ S) (e : Exterior (list q₀ U S) (low q₀ U S) m) :
    Exterior (list q₀ U s₀) (low q₀ U s₀) m := by
  cases m with
  | plain => trivial
  | specified _ _ _ =>
    rcases e with a|a
    · exact Or.inl a
    refine Or.inr ?_
    rintro _ (⟨j,h,rfl,x⟩|⟨j,h,rfl,x⟩)
    · exact a _ (Or.inl ⟨j,sub h,rfl,x⟩)
    exact a _ (Or.inr ⟨j,sub h,rfl,x⟩)

include r₀ pr home away vis scope in
lemma mark (sub : s₀ ⊆ S) (cur : j₁ ∈ s₀)
    (order : ∀ j ∈ s₀, rank α root U j₁ ≤ rank α root U j)
    (tag : tagged U q₀ j₁) (p₀ : Ed q₀ → RoughPin) :
    marked Y₁ (tagged U q₀) s₀ j₁ p₀ (Volume.laws w cal₀ A v L U j₁) (saving n) := by
  apply Measured.section_bound (β:=β) (i:=i) (o:=o) (use:=use) (t₀:=t₀) (Y₀:=Y₀)
    r₀ tag pr home away cur order (shrink sub scope) p₀ z₁
  rintro _ ⟨q,⟨m,e,h⟩,rfl⟩
  obtain ⟨P,hn,hc,a,b⟩ := vis q m
  exact ⟨q,⟨P,hn,hc,a,fun j f => b j (sub f)⟩,rfl,e,h⟩

instance sigma (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (v : ℝ) (L : Volume.Shell q₀) (U : Set (Sym2 (Fin n))) (j : Ed q₀) :
    SigmaFinite (Volume.laws w cal A v L U j) :=
  SigmaFinite.withDensity_of_ne_top' (Volume.tariff_fin w cal A v L U j)

end
end CoulombR12.MixedPins
