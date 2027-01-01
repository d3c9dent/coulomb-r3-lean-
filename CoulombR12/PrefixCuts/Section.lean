import CoulombR12.PrefixCuts.Boundary

/-! Only pins in the retained component and the one incident pin at entry are used. No phase equality is required on discarded branches. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixCuts
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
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
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Cuts (exponent)
open Successive
open PrefixVolume (Presented)
open FixedCoordinates (Prepared)
set_option maxRecDepth 4096

open Restoration (edge_cross Bridges)
variable {t' : Pins.Times n} {ρ' : H.verts → ℝ} {p : Scales.Tiny w ε}
    (v₀ : BridgeEstimates.Bounds p cal₀ A Λ β M K d D Z (exponent A) k n)
    (h : Prepared w cal₀ A Λ β d M ε D Z r H hn hc)
    (h' : Prepared w cal₀ A Λ β d M ε D Z r H hn hc')
    (f : Response.Record w B A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w B A M K d Z k b r hn hc' q t' ρ' U Y₀ o)
    (pr : Priority G root parent child tags weak)

structure RetainedData (T : Twin P Q) (B : VlasovBackground) (A : Graph.Settings)
    (G : SimpleGraph H.verts) (c c' : Scene H) (tags weak : Set (Sym2 H.verts))
    (V : Set H.verts) (parent : H.verts) (C : ℝ) : Prop where
  span : c.forest ≤ G
  tagged : ∀ e ∈ tags, embedEdge H e ∈ c.distinguished ∧ e ∈ G.edgeSet
  raised : Changed B A H T.size T.l.one weak
  raised' : Changed B A H T.size T.r.one weak
  dates : ∀ j ∈ H.edgeSet, c.t j ≠ c'.t j → ∃ e ∈ tags, embedEdge H e = j
  anchors : ∀ x ∈ V, ∀ y ∈ V, c.R.Adj x y → c.L.anchor x = c'.L.anchor x
  fixed : ∀ x ∈ V, ∀ y, y ∈ V ∨ y = parent → G.Adj x y → s(x,y) ∉ tags ∪ weak →
    activeTime c x y ∈ common P Q ∧ distE P Q x y (activeTime c x y) ≤ C ∧
    (c.forest.Adj x y → dy P Q x y (activeTime c x y) = 0 ∧ dw P Q x y (activeTime c x y) = 0)
  guard : ∀ x ∈ V, ∀ y ∉ V, c.π.middle = some s(x,y) → Light T B A H (exponent A) s(x,y)

structure Transition (T : Twin P Q) (B : VlasovBackground) (A : Graph.Settings)
    (G : SimpleGraph H.verts) (c c' : Scene H) (tags weak : Set (Sym2 H.verts))
    (root parent child : H.verts) (v C C₀ : ℝ) : Prop where
  step : Down G root parent child
  first : Starts P Q root n v C₀
  lower : parent ≠ root → Priority G root parent child tags weak ∧
    RetainedData T B A G c c' tags weak (left G root tags weak) parent (C*boxScaleP0 n v)

variable (sd : RetainedData T B A G (q.scene r t ρ U Y₀) (q.scene r t' ρ' U Y₀)
      tags weak (left G root tags weak) parent C)
include sd pr in
lemma recorded : Restore.Together q r t t' ρ ρ' U Y₀ (left G root tags weak) := by
  refine ⟨?_,sd.anchors⟩
  intro x i y j m
  by_contra a
  obtain ⟨e,u,eq⟩ := sd.dates _ m a
  rw [names e eq] at u
  exact pr.untouched i j (sd.tagged s(x,y) u).2 (.inl u)

include sd pr f in
lemma tags_left : Marked B A H hn hc tags := by
  intro e he
  have v := sd.tagged e he
  exact (f.dist _ (embedded (edges_iff.mpr (edgeSet_mono pr.sub v.2)))).mpr v.1

end
end CoulombR12.PrefixCuts
