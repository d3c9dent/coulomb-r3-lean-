import CoulombR12.Integrals.Sample

/-! Transfer the fan bound from a single stopped history to the labelled tree. No further history needs to be selected during packing. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Integrals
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
    (lim : ForceTree.Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)
open ForceTree
variable {J₂ : SimpleGraph V} {hJ : Matching J} {h₂ : Matching J₂}
    {M₀ : ℕ} {B₀ P₀ : ℝ} {mode : Option Bool}
variable {Q₀ : Finset (Sym2 V)} {u₁ : PhasePoint} {K₀ K₁ r₃ : ℝ}
    {active : V → Prop} [DecidablePred active]
variable (q₁ : Both F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ σ p hn hc x)
    (s₁ : Sample F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ Q Q₀ anchor p u₁ hn hc x σ)
    (w : Witnesses F S r₁ u₀ Λ c d D m M₁ M K L n b J J₂ Q Q₀ anchor Z₀)

lemma restrict_fan {V : Type u} {W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D : SimpleGraph V} {G : SimpleGraph W} (f : D →g G) (inj : Injective f)
    (p : FanPathBound G M₀) : FanPathBound D M₀ := by
  intro x y k hk F h r
  have ff := List.map_injective_iff.mpr inj
  rw [←Finset.card_image_of_injective F ff]
  apply p (f x) (f y) k hk
  · intro u a
    obtain ⟨l,m,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨⟨b,c,d,e,g,n₁,n₂,n₃⟩,k⟩ := h l m
    simp only [IsSimplePresentPath,List.length_map,List.head?_map,List.getLast?_map,d,e,
      Option.map_some,List.isChain_map,← List.map_dropLast,←List.map_tail]
    exact ⟨⟨b,c,trivial,trivial,g.imp (fun _ _ a => f.map_rel a),
      n₁.map inj,n₂.map inj,n₃.imp_left (List.Nodup.map inj)⟩,k⟩
  intro u hu v hv ne
  obtain ⟨l,a,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨l',b,rfl⟩ := Finset.mem_image.mp hv
  have dis := r a b (fun m => ne (congrArg (List.map f) m))
  simp only [InternallyDisjoint,pathInternals,←List.map_tail,←List.map_dropLast,
    Finset.disjoint_left,List.mem_toFinset,List.mem_map] at dis ⊢
  rintro _ ⟨x,h,rfl⟩ ⟨y,k,e⟩
  exact dis h ((inj e) ▸ k)

include s₁ in
theorem Sample.present (small : r₁.β ≤ Fan.β₀/4000)
    (event : Fan.AllPrefixes F u₀ r₁.C (monitor F S c d D m n) M₀ x.val) :
    ∃ P : SimpleGraph V, FanPathBound P M₀ ∧
      ∀ e ∈ Q₀, IsPresentChord b.G b.tree P e := by
  obtain ⟨_,_,h,t⟩ := s₁.both.all.stopped
  obtain ⟨_,d,m⟩ := h.endpoint s₁.both.all.delta t
  have q := event x.property B (Fan.checked h) m.arms
    (Fan.trees small d h.orbit h.past.tests)
  let G := Fan.graph F u₀ B x.val
  let f : G.comap σ →g G := ⟨σ,fun a => a⟩
  refine ⟨G.comap σ,restrict_fan f s₁.both.all.layout.inj q.bound,?_⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro e
    obtain ⟨_,r⟩ := s₁.short i j e
    exact r.fan h s₁.both.all.layout.inj

end
end CoulombR12.Integrals
