import CoulombR12.MixedPins.Actual
import CoulombR12.MixedPins.TreeSection

/-! Conditional integration of the actual ratios in the two exponents used in the packing estimates. -/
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

variable (field : B₁.B = Window.canonical F.toDensity)
    (lim : ForceTree.Limits F cal₀ w A Λ C M (pathTime w σ Z k b) (100*D) 2 n)
    (validTime : ∀ j, -a ≤ (g₁ j).1)
    {mat : Rays.Matching J₂}

variable {ρ₁ : ℝ} {L₀ : ℝ}

def totalPrice (B : VlasovBackground) (A : Graph.Settings) (q₀ : Branch H)
    (U : Set (Sym2 (Fin n))) (S : Finset (Ed q₀)) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∏ j ∈ S, weakPrice B A q₀ U hn hc j

def paid (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings) (n : ℕ) (L₀ : ℝ) :=
  Inflate.cost n (Volume.constant w F.base A) F.base.T A.Tbar A.ζ
    (Inflate.stretch (Window.canonical F.toDensity) a σ) 1 ≤ 1/(L₀*blockCount n)

theorem paid_eventually (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings)
    (zp : 0 < A.ζ) (xp : 1 ≤ L₀) : ∀ᶠ n : ℕ in atTop, paid w F A n L₀ :=
  tendsto_natCast_atTop_atTop.eventually
    (Inflate.room zp (zero_le_one.trans (le_max_left ..) : 0 ≤ Volume.constant w F.base A)
      F.base.hT.le A.tp.le xp (Inflate.stretch (Window.canonical F.toDensity) a σ) 1)

def extCost (q₀ : Branch H) (U : Set (Sym2 (Fin n))) (S : Finset (Ed q₀)) (L₀ : ℝ) :=
  ∏ j ∈ S, test (tagged U q₀) (saving n) (Inflate.price n L₀) j

def active (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b i : ℕ)
    (J₁ : Set PhasePoint) (q₀ : Branch H) (m : Coordinates.Range.Mode H) (o : Bool)
    (t₀ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (α : Orientation q₀) (root : H.verts) (use : Set (Ed q₀)) (L : Volume.Shell q₀)
    (S : Finset (Ed q₀)) (J₂ : SimpleGraph H.verts) (z : PhasePoint)
    (ρ₁ : ℝ) (c₁ : ℝ≥0∞) (p : Ed q₀ → RoughPin) (x : ℝ≥0∞) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times p) (points p z) P hn hc ∧
    (∀ j ∈ S, ¬tagged U q₀ j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁) ∧
    (∀ j, -a ≤ (p j).1) ∧ J₂ = graph full σ A P H ∧
    x ≤ c₁ * totalPrice F.base A q₀ U S hn hc ^ ρ₁

lemma stage (F : FlowData a σ) (tree : q₀.tree.IsTree) (root : H.verts) :
    ∃ B₁ : CoulombR12.Route.Frame H.verts a σ, Placed B₁ q₀ root ∧ B₁.B = Window.canonical F.toDensity :=
  ⟨⟨q₀.tree,tree,Classical.decRel _,root,Window.canonical F.toDensity,
    Tree.regular F.toDensity F.ha.le F.base.hT.le,
    ⟨fun _ => 0,fun _ => integrableOn_zero⟩,fun _ => 0⟩,⟨rfl,rfl⟩,rfl⟩

include r₀ pr home away scope delta term ok lim in
theorem exterior_sup (mode : ρ₁ = 1 ∨ ρ₁ = 5/4) (pay : paid w F A n L₀) (mf : Measurable f)
    (witness : ∀ q, equal S p₀ q → ∀ x < f q,
      active F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L S J₂ z₁ ρ₁ c₁ q x) :
    lmarginal (Volume.laws w cal₀ A v L U) S f p₀ ≤ c₁ * extCost q₀ U S L₀ := by
  let E := {q | equal S p₀ q ∧ f q ≠ 0}
  rcases E.eq_empty_or_nonempty with h|⟨g,l,u⟩
  · apply fold (E:=∅) (rank:=rank α root U) (w:=fun _ _ => 1) _ mf Finset.Subset.rfl
    · intro q eq nz
      have t : q ∈ E := ⟨eq,nz⟩
      simp [h] at t
    intro s _ j _ _ p
    exact ⟨fun _ => 0,measurable_const,by simp,by simp⟩
  obtain ⟨P,hn,hc,a₁,_,_,e,_⟩ := witness g l 0 (pos_iff_ne_zero.mpr u)
  obtain ⟨B₁,loc,field⟩ := stage F a₁.real.span.2.2 root
  have mat : Rays.Matching J₂ := e.symm ▸ matching r₀ loc a₁ delta term ok full
  let V₁ := Rays.pulses B₁ C n J₂ mat
  have each : ∀ q ∈ E, ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
      Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
        (times q) (points q z₁) P hn hc ∧
      (∀ j ∈ S, ¬tagged U q₀ j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁) ∧
      ForceTree.Layout full P A B₁ V₁.H Subtype.val := by
    rintro q ⟨p,h⟩
    obtain ⟨P,t,v,y,b,_,r,_⟩ := witness q p 0 (pos_iff_ne_zero.mpr h)
    refine ⟨P,t,v,y,b,?_⟩
    change ForceTree.Layout full P A B₁ J₂ Subtype.val
    rw [r]
    exact layout r₀ loc y delta term ok full
  apply tree_section (U₁:=V₁) r₀ pr home away scope loc r₀.regular.reg each lim.length
    (by rw [field]; exact pay) mf
  intro q p h
  refine ⟨⟨p,h⟩,?_⟩
  by_contra! lt
  obtain ⟨x,hx,hf⟩ := exists_between lt
  obtain ⟨P,_,hc,a₁,ch,t,e,v⟩ := witness q p x hf
  have r := comparison (mat:=mat) r₀ away loc a₁ delta term ok field lim t
    (Or.inl ⟨rfl,rfl⟩) e
  have c := weak_product a₁ r₀.regular.reg ch r
  refine hx.not_ge (v.trans (mul_le_mul_right ?_ _))
  rcases mode with rfl|rfl
  · rw [ENNReal.rpow_one]
    exact c.2
  exact c.1

include r₀ pr home away scope delta term ok lim in
theorem exterior (mode : ρ₁ = 1 ∨ ρ₁ = 5/4) (pay : paid w F A n L₀) (mf : Measurable f)
    (witness : ∀ q, equal S p₀ q → f q ≠ 0 →
      active F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L S J₂ z₁ ρ₁ c₁ q (f q)) :
    lmarginal (Volume.laws w cal₀ A v L U) S f p₀ ≤ c₁ * extCost q₀ U S L₀ := by
  apply exterior_sup r₀ pr home away scope delta term ok lim mode pay mf
  intro q p x lt
  obtain ⟨P,h,t,r,b,u,e,k⟩ := witness q p (ne_of_gt (bot_le.trans_lt lt))
  exact ⟨P,h,t,r,b,u,e,lt.le.trans k⟩

end
end CoulombR12.MixedPins

