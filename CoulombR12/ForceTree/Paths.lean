import CoulombR12.ForceTree.Pins

/-! Produce the two short-path hypotheses from the hot-vertex test on the entire physical star, including incident edges outside the path. -/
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
variable (check₀ : ShortPath F u₀ hn hc b σ p v y d₂)
    (res : Result B hn hc U σ p ε H₀)

def Hot (B : GroupSystem n) (u₀ : Graph.Settings) (b : Frame V a T)
    (σ : V → Fin n) (q : Sym2 V) :=
  ∃ i ∈ b.inside q, ∃ k, σ i ≠ k ∧ high reduced B T u₀ (σ i) k

include h in
lemma lower (d : high reduced B T u₀ i j) : high full B T u₀ i j :=
  (Real.rpow_le_rpow_of_exponent_le (by linarith [h.setup.n₃])
    (show full.threshold ≤ reduced.threshold from reduced.hard)).trans_lt d

include lim field root check₀ in
theorem incident (data : History F S r₁ u₀ Λ c d D m M₁ M K L full b J σ p hn hc x)
    (hot : Hot B u₀ b σ s(v,y)) :
    Short.Incident F u₀ hn hc x (pulses b C n J match₀) σ p v y
      (Primitive.cap F C) (window F C) := by
  have g := result lim field data root (ε:=error n) (.inl ⟨rfl,rfl⟩)
  obtain ⟨_,_,h,_⟩ := data.stopped
  refine ⟨Layout.trace data.layout (check₀.fan h data.layout.inj) h,?_,check₀.present,?_,
    fun i _ => g.dyn.bound i,?_,fun i j a f _ => (g.scale i j a f).le⟩
  · obtain ⟨i,l,k,ne,u⟩ := hot
    obtain ⟨j,e,rfl⟩ := data.layout.all i k ne (lower h u)
    exact ⟨i,l,j,e,(reads (l:=reduced) h ne).mp u⟩
  · intro i _ t ht
    have p : 0 ≤ error n := Real.rpow_nonneg (by positivity) _
    exact (g.dyn.dist i t ht).trans (by linarith)
  intro i f
  have z := path_pin lim data check₀ f
  obtain ⟨_,k,_⟩ := f
  have q := valid_pin data g (z:=treeParent b.G b.tree b.root i k) (o:=i)
    ⟨k,rfl⟩ (le_refl _)
  exact ⟨g.valid i,q.1,q.2,z.1,fun _ => z.2⟩

include lim field root check₀ in
theorem ordinary (data : History F S r₁ u₀ Λ c d D m M₁ M K L reduced b J σ p hn hc x) :
    Short.Ordinary F u₀ hn hc (pulses b C n J match₀) σ p v y
      (Primitive.cap F C) (window F C) := by
  have g := result lim field data root (ε:=Route.coarse n) (.inr ⟨rfl,rfl⟩)
  refine ⟨data.layout.inj.ne check₀.ne,check₀.present,fun i _ => g.dyn.dist i,
    fun i _ => g.dyn.bound i,?_⟩
  intro i f
  have z := path_pin lim data check₀ f
  obtain ⟨_,k,_⟩ := f
  have q := valid_pin data g (z:=treeParent b.G b.tree b.root i k) (o:=i)
    ⟨k,rfl⟩ (le_refl _)
  exact ⟨q.1,z.2⟩

theorem clear (lay : Layout reduced B u₀ b J σ)
    (cold : ¬Hot B u₀ b σ q) : b.quiet J q :=
  fun i e j a => cold ⟨i,e,σ j,lay.inj.ne a.ne,lay.kept a⟩

end
end CoulombR12.ForceTree
