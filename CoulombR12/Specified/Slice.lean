import CoulombR12.Specified.Attach

/-! Identify the exact conditional volume with a section under the vertex product law. -/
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

def slice (α : Orientation q₀) (D₀ : Finset (Ed q₀)) (p : Ed q₀ → RoughPin)
    (J : H.coe.Subgraph) (a : H.verts → RoughPin)
    (E : Set (Config (Ed q₀))) :=
  {x : Config H.verts | (∀ y ∈ J.verts, x.1 y = a y) ∧ (mix α D₀ p x.1,x.2) ∈ E}

lemma slice_meas (α : Orientation q₀) (D₀ : Finset (Ed q₀)) (p : Ed q₀ → RoughPin)
    (J : H.coe.Subgraph) (a : H.verts → RoughPin) (me : MeasurableSet E) :
    MeasurableSet (slice α D₀ p J a E) := by
  change MeasurableSet ({x : Config H.verts | ∀ y ∈ J.verts, x.1 y = a y} ∩
    ((fun x : Config H.verts => (mix α D₀ p x.1,x.2)) ⁻¹' E))
  refine MeasurableSet.inter ?_ (me.preimage (((mix_meas α D₀ p).comp measurable_fst).prodMk
    measurable_snd))
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun ((measurable_pi_apply y).comp measurable_fst) measurable_const

def frozen (J : H.coe.Subgraph) (p : H.verts → RoughPin) (x : {x // ¬outside J x}) := p x.val

include area home held away in
lemma fee_eq (ν : Ed q₀ → Measure RoughPin) [∀ j, IsFiniteMeasure (ν j)]
    (me : MeasurableSet E) (p : Ed q₀ → RoughPin) (z : PhasePoint)
    (a : H.verts → RoughPin) :
    sectionCost ν D₀ E p z =
    Measure.pi (fun y : Subtype (outside J₄) => assign tree root ν y)
      (roughPinSection (outside J₄) (frozen J₄ a)
        (Integrals.setAt (slice α D₀ p J₄ a E) z)) := by
  let e := exteriorIndex home tree held away area
  let f := MeasurableEquiv.piCongrLeft (fun _ => RoughPin) e
  let G := fun y => (updateFinset p D₀ᶜ y,z)
  have mg : Measurable G := measurable_updateFinset.prodMk measurable_const
  have b := measurePreserving_piCongrLeft (fun j => ν j.val) e
  have eq : roughPinSection (outside J₄) (frozen J₄ a)
      (Integrals.setAt (slice α D₀ p J₄ a E) z) = f ⁻¹' (G ⁻¹' E) := by
    ext y
    let r := receive (outside J₄) (frozen J₄ a) y
    have s : ∀ x ∈ J₄.verts, r x = a x :=
      fun x hx => (receive_at _ (frozen J₄ a) y).2 ⟨x,not_not.mpr hx⟩
    change ((∀ x ∈ J₄.verts, r x = a x) ∧ (mix α D₀ p r,z) ∈ E) ↔ G (f y) ∈ E
    rw [and_iff_right s,mix_eq home tree held away area]
  rw [eq,free_law tree home]
  exact (b.measure_preimage (me.preimage mg).nullMeasurableSet).symm

end
end CoulombR12.Specified
