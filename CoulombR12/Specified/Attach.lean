import CoulombR12.Specified.Clock
import CoulombR3.Section3.SeedProduct

/-! Index the external edges by their child vertices, retaining arbitrary fixed internal data. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Specified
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

open Restriction (Source Envelope Prepared Plan Majorant)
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
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (plan : Plan F A q₀ m u U α root D₀ S J₂ ask)
    (major : Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f D₀ h)

open Coordinates.Range (LocalLock)
open Specification (Lengths TimeLocal same_anchor)
open TreeVolume (Held outside internal_iff)
open Successive (normalized orderly)
variable {J₄ : H.coe.Subgraph} {ξ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
    {B₁ : CoulombR12.Route.Frame H.verts a σ} {J₃ : SimpleGraph H.verts}
    {g₁ : Ed q₀ → RoughPin} {p₁ : H.verts → RoughPin}
    {E : Set (Config (Ed q₀))}
    (lk : LocalLock q₀.order J₄)
    (gen : Ordering.Generated w B A k i hn hc q)
    (res : Ordering.Result w B A k i hn hc (.specified J₄ ξ cut) q₀)
    (home : root ∈ J₄.verts) (local₁ : ∀ x ∈ J₄.verts, TimeLocal J₄ u x)
    (tree : q₀.tree.IsTree) (held : Held tree J₄) (away : Away α root)

open Unmarked (back back_meas)
open Specification (Core inner freeIndex PinsOut)
open MixedPins (Placed array value clockAt atRoot)
open TreeVolume (assign receive receive_at freeEdge free_law)
open Restriction (sectionCost)
variable (loc : Placed B₁ q₀ root)
    (area : ∀ j : Ed q₀, j ∈ D₀ ↔ j.val ∈ J₄.edgeSet)
    (relax : ∀ j ∉ D₀, ¬paired q₀ j)
    (outside_free : ∀ j ∉ D₀, ¬tagged U q₀ j)

def mix (α : Orientation q₀) (D₀ : Finset (Ed q₀)) (p : Ed q₀ → RoughPin)
    (y : H.verts → RoughPin) : Ed q₀ → RoughPin :=
  fun j => if j ∈ D₀ then p j else y (α.child j)

lemma mix_meas (α : Orientation q₀) (D₀ : Finset (Ed q₀)) (p : Ed q₀ → RoughPin) :
    Measurable (mix α D₀ p) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases t : j ∈ D₀
  · simpa only [mix,ite_eq_left t] using
      (measurable_const : Measurable (fun _ : H.verts → RoughPin => p j))
  simpa only [mix,ite_eq_right t] using
    (measurable_pi_apply (X:=fun _ : H.verts => RoughPin) (α.child j))

include area home held away in
def exteriorIndex : Subtype (outside J₄) ≃ ↥(D₀ᶜ) :=
  (freeIndex held away home).trans (Equiv.subtypeEquivRight fun j => by
    rw [Finset.mem_compl,area]; rfl)

include area home held away in
lemma index_at (y : Subtype (outside J₄)) :
    (exteriorIndex home tree held away area y).val = freeEdge tree root home y := rfl

include area home held away in
lemma mix_eq (fixed : {i // ¬outside J₄ i} → RoughPin) (p : Ed q₀ → RoughPin)
    (y : PinsOut J₄) :
    mix α D₀ p (receive (outside J₄) fixed y) =
    updateFinset p D₀ᶜ (MeasurableEquiv.piCongrLeft (fun _ => RoughPin)
      (exteriorIndex home tree held away area) y) := by
  funext j
  by_cases m : j ∈ D₀
  · simp [mix,updateFinset,m]
  let e := exteriorIndex home tree held away area
  let v : ↥(D₀ᶜ) := ⟨j,Finset.mem_compl.mpr m⟩
  obtain ⟨x,h⟩ := e.surjective v
  have a : α.child j = x.val := by
    change α.child v.val = _
    rw [←h]
    exact (away.endpoints tree ⟨x.val,fun a => x.property (a.symm ▸ home)⟩).1
  rw [mix,ite_eq_right m,a,(receive_at _ _ _).1 x,updateFinset,dite_eq_left v.property]
  change y x = MeasurableEquiv.piCongrLeft (fun _ => RoughPin) e y v
  rw [←h,MeasurableEquiv.piCongrLeft_apply_apply]

end
end CoulombR12.Specified
