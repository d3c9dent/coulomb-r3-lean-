import CoulombR12.Measured.Cover

/-! The R12 launch:block and launch:separate conditional charge on any projected tree section. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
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
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

variable (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₁ y₁ P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₂ y₂ Q hn hc')
    (tag : tagged U q₀ j₁)


open Successive (Exterior rank list low Remaining)
variable {S : Set (Ed q₀)}
    (pr : Proper q₀.order)
    (s₁ : Remaining α U root m j₁ S v C₀ v₁ v₂ y₁ y₂)
    (ch : ∀ j ∈ S, ¬tagged U q₀ j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁)
    (ch' : ∀ j ∈ S, ¬tagged U q₀ j → Graph.enlarged F.base A (edge H hn hc' j.val) Q.t₁)

include a₁ a₂ pr s₁ ch ch' r₀ in
lemma condition : (v₁ j₁,y₁.1 j₁) ∈ cover F w cal₀ A M C₀ v J₁ i α t₀ U Y₀ L v₂ Q j₁ := by
  have f : Successive.Verified F w cal₀ A Λ β d M ε D Z C₀ k b n :=
    Successive.verified r₀.regular r₀.small r₀.limit r₀.M₁ r₀.width
  have g := Successive.apply_cut a₁.real a₂.real pr a₁.rel a₂.rel r₀.tiny f a₁.fit
    s₁ r₀.lo ch ch' a₁.shell a₂.shell
  exact member r₀ a₁ a₂ s₁.tag pr s₁.times g

def times (g : Ed q₀ → RoughPin) : Times q₀ := fun j => (g j).1

def points (g : Ed q₀ → RoughPin) (z : PhasePoint) : Phases (Ed q₀) × PhasePoint :=
  (fun j => (g j).2,z)

def Live (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b i : ℕ)
    (J₁ : Set PhasePoint) (q : Branch H) (m : Coordinates.Range.Mode H) (o : Bool)
    (t₀ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts))
    (α : Orientation q) (root : H.verts) (use : Set (Ed q)) (L : Volume.Shell q)
    (S : Set (Ed q)) (g : Ed q → RoughPin) (z : PhasePoint) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q m o t₀ U Y₀ α root use L
      (times g) (points g z) P hn hc ∧
    ∀ j ∈ S, ¬tagged U q j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁

variable {E : Set RoughPin}
include r₀ pr tag in
/-- A conditional *outer* measure estimate. The choice of the representative
does not require a measurable selection. The unmarked times are conditioned on. -/
theorem section_bound (home : q₀.order.z root = root) (away : Away α root)
    (now : j₁ ∈ S) (order : ∀ j ∈ S, rank α root U j₁ ≤ rank α root U j)
    (scope : Exterior (list q₀ U S) (low q₀ U S) m)
    (ref : Ed q₀ → RoughPin) (z : PhasePoint)
    (h : ∀ x ∈ E, ∃ g, Live F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L S g z ∧
      g j₁ = x ∧ (∀ j ∉ S, g j = ref j) ∧ ∀ j, ¬tagged U q₀ j → (g j).1 = (ref j).1) :
    Volume.laws w cal₀ A v L U j₁ E ≤ saving n := by
  rcases E.eq_empty_or_nonempty with e|⟨x,u⟩
  · rw [e,measure_empty]
    exact bot_le
  obtain ⟨g,⟨Q,hn,hc',a₂,ch'⟩,_,fixed,clock⟩ := h x u
  apply le_trans _ (price r₀ a₂ tag)
  apply measure_mono
  intro y e
  obtain ⟨f,⟨P,_,hc,a₁,ch⟩,rfl,fix,cl⟩ := h y e
  have d : Remaining α U root m j₁ S v C₀ (times f) (times g) (points f z) (points g z) := by
    refine ⟨home,away,now,tag,order,scope,?_,?_,?_⟩
    · simp only [points,sub_self,norm_zero]
      exact mul_nonneg r₀.width (boxScaleP0_pos (zero_lt_one.trans_le r₀.limit.n₁)).le
    · intro j ne
      exact by_contra fun a => ne ((cl j a).trans (clock j a).symm)
    intro j m
    exact (fix j m).trans (fixed j m).symm
  exact condition r₀ a₁ a₂ pr d ch ch'

end
end CoulombR12.Measured
