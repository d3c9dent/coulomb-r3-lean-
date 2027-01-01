import CoulombR12.Integrals.Region

/-! Fixing the anchor and all hard children of the root fixes the entire root force, including after passing to the reduced set. -/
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

def Locked (b : Frame V a T) (J : SimpleGraph V) (active : V → Prop)
    (anchor : (V → RoughPin) → Icc (-a) T) :=
  (∀ y, J.Adj b.root y → ¬ active y) ∧
    ∀ p q, (∀ i, ¬active i → p i = q i) → anchor p = anchor q

variable (lock : Locked b J active anchor) (sub : U.H ≤ J)

include lock sub in
omit [DecidablePred active] in
lemma root_force {q : V → RoughPin} (s : ∀ i, ¬active i → p i = q i) :
    (U.forces p).force b.root = (U.forces q).force b.root := by
  have n : ¬∃ y, roughChild b.G b.tree b.root U.H y b.root := by
    rintro ⟨y,h,_⟩
    simp at h
  by_cases e : ∃ y, roughChild b.G b.tree b.root U.H b.root y
  · have a := lock.1 e.choose (sub e.choose_spec.choose_spec.2)
    simp only [Frame.Pulses.forces,Frame.incident,roughIncident,dite_eq_left e,s _ a]
  simp only [Frame.Pulses.forces,Frame.incident,roughIncident,dite_eq_right e,ite_eq_right n]

include lock sub in
omit [DecidablePred active] in
lemma fixed_root {q : V → RoughPin} (s : ∀ i, ¬active i → p i = q i) :
    Short.toZero U anchor p z₀ = Short.toZero U anchor q z₀ := by
  have r (t u : Icc (-a) T) (k : t = u)
      (g h : ℝ → R3) (g₀ : IntegrableOn g (Icc (-a) T))
      (h₀ : IntegrableOn h (Icc (-a) T)) (eq : g = h) :
      (b.B.flow t.property g₀).atPhase z₀ 0 = (b.B.flow u.property h₀).atPhase z₀ 0 := by
    subst u h; rfl
  exact r _ _ (lock.2 p q s) _ _ _ _ (root_force lock sub s)

def setAt (Z₀ : Set ((V → RoughPin) × PhasePoint)) (z : PhasePoint) :=
  {p | (p,z) ∈ Z₀}

def join (fixed : {i // ¬ active i} → RoughPin) (q : Subtype active → RoughPin) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) active).symm (q,fixed)

omit [Fintype V] [DecidableEq V] in
lemma join_eq (fixed : {i // ¬ active i} → RoughPin) (q : Subtype active → RoughPin)
    (i : V) (m : ¬active i) : join fixed q i = fixed ⟨i,m⟩ :=
  congrArg (fun pair : (Subtype active → RoughPin) × ({i // ¬active i} → RoughPin) =>
    pair.2 ⟨i,m⟩)
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) active).apply_symm_apply (q,fixed))

include lock sub in
lemma raw (fixed : {i // ¬ active i} → RoughPin) (z : PhasePoint) :
    roughPinSection active fixed (setAt Z₀ z) ⊆ roughPinSection active fixed
      (Short.fiber U anchor Z₀ (Short.toZero U anchor (join fixed 0) z)) := by
  intro q h
  change (join fixed q,Short.toAnchor U anchor (join fixed q)
    (Short.toZero U anchor (join fixed 0) z)) ∈ Z₀
  rw [fixed_root lock sub (p:=join fixed 0) (q:=join fixed q)
    (fun i m => (join_eq _ _ _ m).trans (join_eq _ _ _ m).symm),Short.inject]
  exact h

end
end CoulombR12.Integrals
