import CoulombR12.Specified.Normalize

/-! The anchor of every internal point, including either endpoint of a block mark, depends only on the internal times. -/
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

open Specification (Core inner)
open Coordinates.Tree (ht shorter)

include res in
lemma parent_internal (mem : x ∈ J₄.verts)
    (par : (scene q₀ i v₁ t₀ U Y₀).L.parent x = some y) :
    s(y,x) ∈ J₄.edgeSet := by
  obtain ⟨_,_,_,_,_,_,stay,path,_⟩ := res.info
  have b := res.gen.sound
  have d := (Coordinates.Tree.basis b.ac b.assign b.sub b.mt (putTimes q₀ v₁)
    (q₀.order.anchors (putTimes q₀ v₁) t₀)).toDirected
  have t := d.adj par
  have l := d.ord _ _ par
  unfold ht at l
  rw [d.ass.2 _ _ t.reachable] at l
  obtain ⟨p,u,m⟩ := ((d.ass.1 x).symm.trans t.symm.reachable).exists_path_of_dist
  obtain ⟨q,v,r⟩ := (d.ass.1 x).symm.exists_path_of_dist
  rw [←m,←r] at l
  apply path _ _ (stay x x SimpleGraph.Reachable.rfl mem) mem q v
  rw [shorter d.ac t u v l,SimpleGraph.Walk.edges_concat,List.concat_eq_append]
  simp

include res in
lemma basis_at (v : Times q₀) :
    Coordinates.Tree.Basis (scene q₀ i v (u v) U Y₀).L q₀.order.forest q₀.order.R
      q₀.order.z (putTimes q₀ v) (q₀.order.anchors (putTimes q₀ v) (u v)) :=
  let b := res.gen.sound
  Coordinates.Tree.basis b.ac b.assign b.sub b.mt _ _

include res lk local₁ in
lemma same_clock (agree : ∀ j : Core q₀ J₄, v₁ j.val = v₂ j.val)
    (x : H.verts) (m : x ∈ J₄.verts) :
    (scene q₀ i v₁ (u v₁) U Y₀).L.anchor x =
    (scene q₀ i v₂ (u v₂) U Y₀).L.anchor x := by
  induction x using WellFounded.induction (measure (ht q₀.order.forest q₀.order.z)).wf with
  | h x ih =>
    have b := basis_at (u:=u) (U:=U) (Y₀:=Y₀) res v₁
    have b' := basis_at (u:=u) (U:=U) (Y₀:=Y₀) res v₂
    cases y : (scene q₀ i v₁ (u v₁) U Y₀).L.parent x with
    | none =>
      have eq : inner J₄ (fun j => (v₁ j,0)) = inner J₄ (fun j => (v₂ j,0)) := by
        funext j
        exact Prod.ext (agree j) rfl
      exact same_anchor (i:=i) (S₀:=Y₀) (F₀:=U) lk res.gen.sound res.sub.1 m
        (b.root_iff.mp y) (local₁ x m) eq
    | some j =>
      have y' : (scene q₀ i v₂ (u v₂) U Y₀).L.parent x = some j := y
      have d := parent_internal res m y
      by_cases p : q₀.order.R.Adj x j
      · rw [b.same p,b'.same p]
        exact ih j (b.ord _ _ y) (J₄.edge_vert d)
      rw [Coordinates.Layout.anchor,Coordinates.Layout.anchor,b.other y p,b'.other y' p]
      let e : Ed q₀ := ⟨s(j,x),res.sub.1 (b.adj y)⟩
      change max (putTimes q₀ v₁ (label q₀ e)) 0 =
        max (putTimes q₀ v₂ (label q₀ e)) 0
      rw [put_eq,put_eq,agree ⟨e,d⟩]

end
end CoulombR12.Specified
