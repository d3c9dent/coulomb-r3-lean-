import CoulombR12.Restriction.Root
import CoulombR12.Restriction.Weights

/-! Fix the high graph and enlarged edges. Internal variables are held until the exterior is integrated. -/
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
    (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (pr : Proper q₀.order) (home : q₀.order.z root = root) (away : Away α root)
    (scope : Exterior (list q₀ U S) (low q₀ U S) m)
    (delta : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n) (ok : room w cal₀ A n)
    (lim : ForceTree.Limits F cal₀ w A Λ C M (pathTime w σ Z k b) (100*D) 2 n)
    (pay : paid w F A n L₀)

lemma valid_clock {b₀ : ℕ} {l : Sym2 (Fin n)}
    (h : t ∈ Dates.admitted F.base A w (labels hn hc) H k b₀ d M Z J hn)
    (hl : l ∈ H.edgeSet) : -A.Tbar ≤ t l := by
  have u := h.1 _ hl
  have y : ∀ e : LocalEdge P, t l ∈ Dates.domain A e → -A.Tbar ≤ t l :=
    fun e h => (neg_le_neg (min_le_left ..)).trans h.1
  rw [Dates.choices] at u
  split at u
  · split at u
    · rw [mem_singleton_iff.mp u]
      exact neg_nonpos.mpr A.tp.le
    exact y _ u.1.2
  exact y (labels hn hc l) (by
    by_contra v
    exact u.2 (.inl (.inl (.inl v))))

def Fixed (S : Finset (Ed q₀)) (u : Times q₀ → H.verts → ℝ) :=
  ∀ p q, equal S p q → u (times q) = u (times p)

def Sector (F : FlowData a σ) (A : Graph.Settings) (q : Branch H)
    (U : Set (Sym2 (Fin n))) (D₀ S : Finset (Ed q)) (J₂ : SimpleGraph H.verts)
    (ask : GroupSystem n → Times q → Prop) :=
  ∀ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (t : Times q), ask P t →
    (∀ j : Ed q, Graph.enlarged F.base A (edge H hn hc j.val) P.t₁ → j ∈ D₀ ∪ S) ∧
    (∀ j ∈ S, ¬tagged U q j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁) ∧
    (∀ j, -A.Tbar ≤ t j) ∧ J₂ = graph Primitive.full σ A P H

def Internal (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b i : ℕ)
    (J₁ : Set PhasePoint) (q : Branch H) (m : Coordinates.Range.Mode H) (o : Bool)
    (u : Times q → H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (α : Orientation q) (root : H.verts) (use : Set (Ed q)) (L : Volume.Shell q)
    (ask : GroupSystem n → Times q → Prop) (f : State n × Times q → ℝ≥0∞)
    (D₀ S : Finset (Ed q)) (p₀ : Ed q → RoughPin) (z : PhasePoint) (ρ : ℝ) (c : ℝ≥0∞) :=
  ∀ (p : Ed q → RoughPin), equal S p₀ p →
    ∀ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q m o (u (times p)) U Y₀ α root use L
      (times p) (points p z) P hn hc → ask P (times p) →
    (totalPrice F.base A q U D₀ hn hc * f (history P 0,times p)) ^ ρ ≤ c

end
end CoulombR12.Restriction
