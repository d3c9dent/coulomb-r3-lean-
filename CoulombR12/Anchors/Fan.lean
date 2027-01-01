import CoulombR12.Anchors.Sample
import CoulombR12.MixedPins.Unlocked

/-! Presence of the entire fundamental cycle including the marked edges, and eligibility for the change of time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Anchors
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
open TreeVolume (assign plant plant_at plant_zero plant_mp incoming)
open Restriction (support)
open MixedPins (Placed array value)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ} {J₃ : SimpleGraph H.verts}
    {g₁ : Ed q₀ → RoughPin} {p₁ : H.verts → RoughPin}
    {E : Set (Config (Ed q₀))} {K₀ K₁ : ℝ}
    (loc : Placed B₁ q₀ root) (tree : q₀.tree.IsTree) (away : Away α root)
    (noblock : ∀ j, ¬paired q₀ j)
    (clear : ∀ j, ¬tagged U q₀ j)
open Unmarked (back start event)
open Volume (ordinaryLaw constant extent ceiling)
open Retiming (Schedule)

open MixedPins (clockAt atRoot)
open Returns (Weights)
open Returns (Threshold)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ : ℝ} {m₁ M₀ : ℕ} {Q₀ Q₁ : Finset (Sym2 H.verts)}
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o (u (times g₁)) U Y₀ α root use L
      (times g₁) (points g₁ z₁) P hn hc)
open CoulombR12.Comparison (monitor)
open ForceTree (Chord ShortPath)
open Integrals (Sample Witnesses HasFan)


open Unmarked (Tests Enough)
open Retiming (remaining)
variable (yes : ask P (times g₁))
    (test : Tests F S₀ w A Λ c₀ d₁ D₁ m₁ D Z α B₁ J₃ Q₁ (remaining B₁ (marked α U) Q₁) ask)
    (enough : Enough F S₀ w A c₀ d₁ D₁ m₁ M₀ ask)

def Visible (F : FlowData a σ) (A : Graph.Settings) (α : Orientation q₀)
    (B₁ : CoulombR12.Route.Frame H.verts a σ)
    (U : Set (Sym2 (Fin n))) (Q₁ : Finset (Sym2 H.verts))
    (ask : GroupSystem n → Times q₀ → Prop) :=
  ∀ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (t : Times q₀), ask P t →
    ∀ x y, s(x,y) ∈ Q₁ → ∀ j, B₁.free s(x,y) (α.child j) →
      tagged U q₀ j ∨ (n:ℝ)^(-Monitor.α₀) ≤
        ForceTree.weight F A hn hc (α.child j).val (α.father j).val

variable (vis : Visible F A α B₁ U Q₁ ask)
    (stop : Monitor.Stopped F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) hn hc x₀)
    (small : w.β ≤ Fan.β₀/4000)

include stop a₁ in
lemma tagged_edge (j : Ed q₀) (h : tagged U q₀ j) :
    (Fan.graph F A P x₀.val).Adj (α.child j).val (α.father j).val := by
  have t := (a₁.real.tags hn hc j).mp h
  rw [α.names] at t
  change Marks.marked (Initial.background F) A.ψ
    (labels hn hc s((α.child j).val,(α.father j).val)) at t
  have ne := α.ne j
  change Fan.present (Fan.effective F A P x₀.val) _ _
  refine ⟨ne,?_⟩
  rw [Fan.reads stop.orbit stop.setup.toSetup A hn hc _ _ ne]
  simp only [Fan.presentWeights,t,↓reduceIte]
  exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ n by omega))
    (neg_nonpos.mpr Fan.α₀_pos.le)).trans (le_max_left ..)

include a₁ yes stop loc away vis in
lemma chord (e : s(x,y) ∈ Q₁) (d : Chord F A hn hc B₁ Subtype.val x y) :
    IsPresentChord B₁.G B₁.tree ((Fan.graph F A P x₀.val).comap Subtype.val) s(x,y) := by
  refine ⟨x,y,rfl,d.ne,d.no,ForceTree.present stop (Subtype.val_injective.ne d.ne) d.present,?_⟩
  apply List.IsChain.imp_of_mem_imp _ (walk_support_isChain B₁.G _)
  have m (i : H.verts) (t : i ∈ (treePath B₁.G B₁.tree x y).support) : i ∈ B₁.inside s(x,y) :=
    List.mem_toFinset.mpr t
  have z (i j) (u : i ∈ B₁.inside s(x,y)) (w : j ∈ B₁.inside s(x,y)) (r : B₁.edge i j) :
      (Fan.graph F A P x₀.val).Adj j.val i.val := by
    have f : B₁.free s(x,y) j := by
      obtain ⟨a,rfl⟩ := r
      exact ⟨w,a,u⟩
    obtain ⟨l,rfl,rfl⟩ := loc.all away r
    rcases vis P hn hc _ yes x y e l f with h|h
    · exact tagged_edge a₁ stop l h
    exact ForceTree.present stop (α.ne l) h
  intro i j hi hj a
  rcases ForceTree.outward (b:=B₁) a with r|r
  · exact (z i j (m i hi) (m j hj) r).symm
  exact z j i (m j hj) (m i hi) r

include prep plan loc a₁ in
lemma unlocked (h : ask P (times g₁)) :
    ∀ x ∈ children α, B₁.ordinary J₂ x := by
  intro x t
  obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp t
  obtain ⟨_,_,_,e⟩ := plan.sector P hn hc _ h
  have lay := MixedPins.layout prep.ready loc a₁ prep.delta prep.term prep.ok Primitive.full
  rw [e]
  intro d₀ f
  obtain ⟨_,p⟩ := loc.branch plan.away j
  rw [p] at f
  exact MixedPins.mark_low a₁ prep.ready.regular.reg j (a₁.real.pair_tag j ((block j).mp m))
    (lay.kept f.symm)

include loc away in
lemma down : ∀ x ∈ children α, 0 < B₁.G.dist B₁.root x := by
  intro x t
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp t
  exact (loc.branch away j).choose

include a₁ in
lemma subset : children α ⊆ marked α U := by
  intro x t
  obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp t
  exact Finset.mem_image_of_mem _ ((mark j).mpr (a₁.real.pair_tag j ((block j).mp m)))

end
end CoulombR12.Anchors
