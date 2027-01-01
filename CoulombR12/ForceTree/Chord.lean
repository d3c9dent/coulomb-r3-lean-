import CoulombR12.ForceTree.Result

/-! Present cycles of the extended fan graph follow from the physical lower weights along the path and chord. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
open Exceptional hiding high
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays Primitive
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable {k : Fin n} (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (inj : Injective σ)
variable {ε M₁ D₁ : ℝ} {Q : Finset (Sym2 V)} {z₀ : PhasePoint}
    {anchor : (V → RoughPin) → Icc (-a) T} {Z₀ : Set ((V → RoughPin) × PhasePoint)}
    {match₀ : Matching J}
variable {τ₀ d₂ R₁ H₀ : ℝ} {flag : Bool} {tag : Sym2 V → Bool}
    (lim : Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)
variable (data : History F S r₁ u₀ Λ c d D m M₁ M K L l b J σ p hn hc x)
    (root : Root B (pulses b C n J match₀) σ p)

structure Chord (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (b : Frame V a T) (σ : V → Fin n) (v y : V) : Prop where
  ne : v ≠ y
  no : ¬ b.G.Adj v y
  present : (n:ℝ)^(-Monitor.α₀) ≤ weight F u₀ hn hc (σ v) (σ y)

structure ShortPath (F : FlowData a T) (u₀ : Graph.Settings) (hn : 3 ≤ n)
    (hc : B.cls = fun _ => 0) (b : Frame V a T) (σ : V → Fin n) (p : V → RoughPin)
    (v y : V) (d₂ : ℝ) : Prop extends Chord F u₀ hn hc b σ v y where
  cost : d₂+Monitor.α₀/2 ≤ 1/10
  point : ∀ i j, b.edge i j → b.free s(v,y) j →
    Point F u₀ hn hc (σ j) (σ i) (p j).1 d₂

include h in
lemma present (ne : i ≠ j) (u : (n:ℝ)^(-Monitor.α₀) ≤ weight F u₀ hn hc i j) :
    (Fan.graph F u₀ B x.val).Adj i j := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have e : Monitor.α₀ = Fan.α₀ := by norm_num [Monitor.α₀,Fan.α₀,Fan.β₀,Fan.γ₀]
  apply (Fan.adjacency nn).2
  refine ⟨ne,.inr ?_⟩
  rw [←e]
  exact u.trans_eq (Graph.reads h.setup.toSetup (B:=F.base) h.first.mem.2 u₀ hn hc i j ne).symm

include h inj in
theorem ShortPath.fan (d : ShortPath F u₀ hn hc b σ p v y d₂) :
    IsPresentChord b.G b.tree ((Fan.graph F u₀ B x.val).comap σ) s(v,y) := by
  refine ⟨v,y,rfl,d.ne,d.no,present h (inj.ne d.ne) d.present,?_⟩
  apply List.IsChain.imp_of_mem_imp _ (walk_support_isChain b.G _)
  have m (i : V) (t : i ∈ (treePath b.G b.tree v y).support) : i ∈ b.inside s(v,y) :=
    List.mem_toFinset.mpr t
  have z (i j) (u : i ∈ b.inside s(v,y)) (w : j ∈ b.inside s(v,y)) (e : b.edge i j) :
      (Fan.graph F u₀ B x.val).Adj (σ j) (σ i) := by
    obtain ⟨a,rfl⟩ := e
    have g := d.point _ j ⟨a,rfl⟩ ⟨w,a,u⟩
    exact present h g.ne g.present
  intro i j hi hj a
  rcases outward (b:=b) a with r|r
  · exact (z i j (m i hi) (m j hj) r).symm
  exact z j i (m j hj) (m i hi) r

end
end CoulombR12.ForceTree
