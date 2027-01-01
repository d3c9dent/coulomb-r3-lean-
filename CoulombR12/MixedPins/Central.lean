import CoulombR12.MixedPins.HardGraph

/-! Replacement dates cannot change a hard pin, whose measured token is exact and central. -/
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

open Moments (Lane absoluteCost)
open PinMoment (threshold)
variable (delta : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (lane : Lane cal A w Λ d M i P)
    {j₂ : Sym2 H.verts}


variable (ok : room w cal₀ A n)
    (big : hard F.base A (edge H hn hc j₂))
    (lab : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (hi : i ≤ w.g)
open Restoration (deleted_bill)

variable {l : Primitive.Level} {J₂ : SimpleGraph H.verts}
open Primitive (high full reduced)

include r₀ a₁ ok in
lemma central (j : Ed q₀) (m : j.val ∈ q₀.order.forest.edgeSet)
    (out : ¬paired q₀ j) (h : hard F.base A (edge H hn hc j.val)) :
    Rays.central (edge H hn hc j.val) M (g₁ j).1 := by
  obtain ⟨_,_,_,lab,r⟩ := a₁.real.pay
  have idx := r.index
  have v := r₀.regular.data.lane _ idx lab.data (lab.tests _ idx)
  obtain ⟨J,τ,_,hi,_,_,_,s,_,atF,_⟩ := r.time.dates
  have x := atF _ m
  change putTimes q₀ (times g₁) (label q₀ j) = τ (label q₀ j) ∨
    Moments.ExtraDate F.base A w i (edge H hn hc j.val) (putTimes q₀ (times g₁) (label q₀ j)) at x
  rw [put_eq] at x
  rcases x with x|x
  · have z := mt (a₁.real.pairs hn hc j).mpr out
    rw [← hi] at z
    have t := Dates.reading lab.data s (a₁.real.member j) z
    change Rays.central _ _ (times g₁ j)
    rw [x]
    exact t.fixed (intense v h).2 (.inl h)
  have c := ok.2 i idx
  rw [←lab.data.size] at c
  exact (c.not_ge ((Moments.hard_mass v _ h).trans x.2.2.2)).elim

include r₀ a₁ loc away delta term ok in
theorem measured (l : Primitive.Level) :
    ForceTree.Measured B₁ (graph l σ A P H) hn hc Subtype.val (array α i t₀ U Y₀ g₁) M := by
  intro x y e adj
  obtain ⟨j,rfl,rfl⟩ := loc.all away e
  have h : high l P σ A (α.child j) (α.father j) := adj.symm.2
  have t : j.val ∈ q₀.order.forest.edgeSet := by
    rw [α.names]; exact forest r₀ a₁ delta term ok adj.symm
  have u : hard F.base A (edge H hn hc j.val) := by
    rw [α.names]
    exact physical a₁ (α.ne j) h
  have off : ¬tagged U q₀ j := by
    intro f
    apply mark_low a₁ r₀.regular.reg j f
    have p : 1 ≤ P.N := by rw [a₁.real.physical_copy.size]; exact r₀.limit.n₁
    exact (Real.rpow_le_rpow_of_exponent_le p l.hard).trans_lt h
  have np := mt (a₁.real.pair_tag _) off
  have c := central r₀ a₁ ok j t np u
  rw [α.names] at c
  rw [entry (loc.inj away),value,ite_eq_right np]
  refine ⟨?_,?_⟩
  · have eq := a₁.rel.kept j t
    rw [datum,ite_eq_right (fun h => np h.1)] at eq
    exact Prod.ext rfl eq
  rw [Sym2.eq_swap]
  exact c

end
end CoulombR12.MixedPins
