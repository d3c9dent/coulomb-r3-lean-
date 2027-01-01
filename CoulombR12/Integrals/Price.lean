import CoulombR12.Integrals.Thresholds

/-! A single constant per tree edge for all three conclusions of p:usecoarse, preserving the factor five for Hölder. -/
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

def factor (F : FlowData a T) (C K₁ : ℝ) :=
  (2 * max 1 (volume (region F C)).toReal) * (4*K₁^4)^2

def price (F : FlowData a T) (C K₁ N : ℝ) (k r : ℕ) :=
  ENNReal.ofReal (factor F C K₁) ^ k * ENNReal.ofReal (N^(-Tree.reserve * r))

lemma factor_ge (F : FlowData a T) (C : ℝ) (h : 1 ≤ K₁) : 1 ≤ factor F C K₁ := by
  unfold factor
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left _ _))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)))

lemma absorb (F : FlowData a T) (C : ℝ) (h : 1 ≤ K₁) {k t : ℕ}
    (kp : 1 ≤ k) (size : t ≤ 2*k) (R : ℝ≥0∞) (root : R ≤ max 1 (volume (region F C))) :
    R * 2 * (4 * ENNReal.ofReal K₁ ^ 4) ^ t ≤ ENNReal.ofReal (factor F C K₁) ^ k := by
  have p : 0 ≤ K₁ := zero_le_one.trans h
  have a : 1 ≤ max 1 (volume (region F C)) := le_max_left _ _
  have e : ENNReal.ofReal (max 1 (volume (region F C)).toReal) = max 1 (volume (region F C)) := by
    rw [ENNReal.ofReal_max,ENNReal.ofReal_one,ENNReal.ofReal_toReal (region_finite F C).ne]
  unfold factor
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),e,ENNReal.ofReal_pow
    (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow p,mul_pow _ _ k,←pow_mul _ 2 k]
  norm_num
  apply mul_le_mul'
  · rw [mul_comm]
    exact (mul_le_mul_right root _).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) a) (by omega))
  · exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (ENNReal.one_le_ofReal.mpr h))) size

lemma pay_one (F : FlowData a T) (C N : ℝ) (h : 1 ≤ K₁) {k t : ℕ}
    (kp : 1 ≤ k) (size : t ≤ 2*k) {R : ℝ≥0∞} (root : R ≤ max 1 (volume (region F C))) :
    R * Short.singleCost K₁ N t ≤ price F C K₁ N k 1 := by
  unfold price Short.singleCost
  simp only [Nat.cast_one,mul_one]
  have e : ENNReal.ofReal K₁^4 ≤ 4*ENNReal.ofReal K₁^4 :=
    le_mul_of_one_le_left' (by norm_num)
  have g := (mul_le_mul_right (pow_le_pow_left' e t) (R*2)).trans (absorb F C h kp size R root)
  apply le_trans _ (mul_le_mul_left g _)
  exact le_of_eq (by ring)

lemma pay_many (F : FlowData a T) (C N : ℝ) (h : 1 ≤ K₁) {k t : ℕ}
    (kp : 1 ≤ k) (size : t ≤ 2*k) (r : ℕ) :
    volume (region F C) * Short.cost K₁ N t r ≤ price F C K₁ N k r := by
  unfold price Short.cost
  rw [←mul_assoc]
  apply mul_le_mul_left
  apply le_trans _ (absorb F C h kp size _ (le_max_right _ _))
  apply mul_le_mul' (le_mul_of_one_le_right' (by norm_num))
  exact pow_le_pow_left' (mul_le_mul_right
    (pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr h) (by decide : 3 ≤ 4)) _) _

end
end CoulombR12.Integrals
