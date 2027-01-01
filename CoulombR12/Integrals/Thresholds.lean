import CoulombR12.Integrals.Parameters

/-! Joint cutoff for the stopped graphs. The estimates hold for any choice of the finite levels, path lengths and pin domination made in this order. -/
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

variable {Y : ∀ n, Set (State n)} (par : Parameters F S r₁ u₀ c d D m M₀ Y)

include par in
theorem Parameters.thresholds (supply : A.Supply.{0} r₁.β) (len : a = u₀.Tbar)
    (small : Initial.fineMark u₀.ψ) (eps : A.tol ≤ u₀.ε)
    (pos : ∀ x ∈ Λ, 0 < x) (cen : 0 ≤ M₁) :
    ∀ᶠ C : ℝ in atTop, ∀ (M K L K₀ K₁ r₀ : ℝ), 0 ≤ K → 0 ≤ L → 1 ≤ K₀ →
      1 ≤ K₁ → 0 ≤ r₀ →
      ∀ᶠ n : ℕ in atTop, ForceTree.Limits F A r₁ u₀ Λ C M₁ M K L n ∧
        Short.Estimates.{u} F S A r₁ u₀ c d D m C (Primitive.cap F C) (window F C)
          K₀ K₁ r₀ (region F C) n := by
  have sm : 100*u₀.ψ ≤ 1/3 := by
    have q := small.2
    unfold Initial.ud at q
    linarith
  filter_upwards [ForceTree.limits F A r₁ u₀ supply len sm eps pos cen,
    eventually_ge_atTop 1] with C h big M K L M' k r kp lp mp k' rp
  obtain ⟨speed,rw⟩ := cap_size F big
  have m := region_meas F C
  have f := region_finite F C
  filter_upwards [h M K L kp lp,
    Short.uniform F S r₁ u₀ A supply par.cp.cp par.dl par.dn.le par.rep big speed rw
      (zero_le_one.trans mp) k' r,
    Short.exterior.{u} F k' rw big mp rp (Primitive.cap F C) m f,
    Short.long.{u} F k' rw big mp rp (Primitive.cap F C) m f] with n x y z h
  exact ⟨x,y,z,h⟩

include par in
theorem Parameters.hasFan
    (all : ∀ p z, (p,z) ∈ Z₀ → ∃ (B : GroupSystem n) (hn : 3 ≤ n)
      (hc : B.cls = fun _ => 0) (x : Free n) (σ : V → Fin n),
      Sample F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ Q Q anchor p z hn hc x σ ∧ x.val ∈ Y n) :
    HasFan F S r₁ u₀ Λ c d D m M₁ M K L n M₀ b J J₂ Q anchor Z₀ := by
  rintro ⟨⟨p,z⟩,v⟩
  obtain ⟨B,hn,hc,x,σ,s,y⟩ := all p z v
  exact ⟨p,z,v,B,hn,hc,x,σ,s,par.fan n _ y⟩

end
end CoulombR12.Integrals
