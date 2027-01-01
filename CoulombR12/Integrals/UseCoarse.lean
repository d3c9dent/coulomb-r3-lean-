import CoulombR12.Integrals.Price

/-! Formulas eq:useone and eq:usemany for measures satisfying Laws and stopped witnesses in both comparison charts. -/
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
variable (laws : Laws b J active C K₀ r₀ F n ν μ)
    (use₀ : ∀ i, b.free s(v,y) i → active i) (onPath : s(v,y) ∈ Q₀)
    (whole : Laws b J (fun _ => True) C K₀ r₀ F n ν μ)
variable (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K₁)
    (pay : Short.Estimates.{u} F S A r₁ u₀ c d D m C (Primitive.cap F C) (window F C)
      K₀ K₁ r₀ (region F C) n) (ma : Measurable anchor) (me : MeasurableSet Z₀)
    (ws : Witnesses F S r₁ u₀ Λ c d D m M₁ M K L n b J J₂ Q Q anchor Z₀)
variable (one : Witnesses F S r₁ u₀ Λ c d D m M₁ M K L n b J J₂ {s(v,y)} Q₀ anchor Z₀)
    (path : b.G.dist v y < 8 → s(v,y) ∈ Q₀)
    (closed : ∀ i, ¬active i → ∀ j ∈ (treePath b.G b.tree b.root i).support, ¬active j)
variable (outside : 8 ≤ count b v y active ∨ ∀ i, b.free s(v,y) i → active i)
    (kp : 1 ≤ b.G.edgeFinset.card)

include kp in
lemma size_tree : Fintype.card V ≤ 2*b.G.edgeFinset.card := by
  have := b.tree.card_edgeFinset
  omega

include lim field whole mass pay ma me one path kp in
theorem use_one :
    ((Measure.pi ν).prod volume) Z₀ ≤ price F C K₁ n b.G.edgeFinset.card 1 :=
  (single lim field whole mass pay ma me one path).trans
    (pay_one F C _ pay.paths.free.cap kp (size_tree kp) (le_max_right _ _))

include lim field laws mass pay ma me one path closed outside kp in
theorem use_fixed (lock : Locked b J active anchor)
    (fixed : {i // ¬ active i} → RoughPin) (z : PhasePoint) :
    Measure.pi (fun i : Subtype active => ν i.val)
      (roughPinSection active fixed (setAt Z₀ z)) ≤ price F C K₁ n b.G.edgeFinset.card 1 := by
  have r := pay_one F C n pay.paths.free.cap kp (size_tree kp) (le_max_left _ _)
  rw [one_mul] at r
  exact (conditional lim field laws mass pay ma me one path closed outside lock fixed z).trans r

include lim field whole mass pay ma me ws kp in
theorem use_many (small : r₁.β ≤ Fan.β₀/4000)
    (fan : HasFan F S r₁ u₀ Λ c d D m M₁ M K L n M₀ b J J₂ Q anchor Z₀)
    (hr : 0 < r₂) (size : packK (2*r₂) M₀ ≤ Q.card) :
    ((Measure.pi ν).prod volume) Z₀ ≤ price F C K₁ n b.G.edgeFinset.card r₂ :=
  (many lim field whole mass pay ma me ws small fan hr size).trans
    (pay_many F C _ pay.paths.free.cap kp (size_tree kp) r₂)

end
end CoulombR12.Integrals
