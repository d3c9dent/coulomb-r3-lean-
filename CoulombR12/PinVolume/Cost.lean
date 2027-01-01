import CoulombR12.Short.Thresholds

/-! Powers are counted per tree edge, with the same constant for one or several chords. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
open scoped Interval RealInnerProductSpace
open Short
open Returns Probe Exceptional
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
variable {q : Sym2 V} {J : SimpleGraph V}
    (plan : Short.Uniform F S A r₁ u₀ c d D m C L R M K r₀ n)
variable {paths : List (Sym2 V)} {Q : Finset (Sym2 V)} {r₂ : ℕ}
    {tag : Sym2 V → Bool} {flag : Bool}
    (f : b.B = Window.canonical F.toDensity)
    (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K)
variable {V₀ : Set PhasePoint} {G₀ : SimpleGraph V} {v₀ : PhasePoint} {M₀ : ℕ}

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def constant (K : ℝ) := (4*K^4)^2

def upper (K N : ℝ) (k r : ℕ) :=
  ENNReal.ofReal (constant K) ^ k * ENNReal.ofReal (N ^ (-Tree.d₀ * r))

lemma large (hk : 1 ≤ K) : 1 ≤ constant K :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk))

lemma product (hk : 1 ≤ K) {k j : ℕ} (s : j ≤ 2*k) :
    (4*ENNReal.ofReal K^4)^j ≤ ENNReal.ofReal (constant K)^k := by
  have p := zero_le_one.trans hk
  unfold constant
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow p,← pow_mul]
  norm_num
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (ENNReal.one_le_ofReal.mpr hk))) s

lemma single_le (hk : 1 ≤ K) (h : 1 ≤ N) {k j : ℕ} (s : j ≤ 2*k) (p : 1 ≤ j) :
    singleCost K N j ≤ upper K N k 1 := by
  have a : (2:ℝ≥0∞) ≤ 4^j := (by norm_num : (2:ℝ≥0∞) ≤ 4).trans
    (le_self_pow₀ (by norm_num) (by omega))
  have g : 2 * (ENNReal.ofReal K^j)^4 ≤ ENNReal.ofReal (constant K)^k := by
    rw [←pow_mul,mul_comm j,pow_mul]
    refine (mul_le_mul_left a _).trans ?_
    rw [←mul_pow]
    exact product hk s
  have v := Tree.relax h (show (0:ℝ) ≤ (↑(1:ℕ) : ℝ) by norm_num)
  simp only [Nat.cast_one,mul_one] at v
  unfold upper singleCost
  simp only [Nat.cast_one,mul_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul' g v)
  ring

lemma many_le (hk : 1 ≤ K) (h : 1 ≤ N) {k j : ℕ} (s : j ≤ 2*k) (r : ℕ) :
    Short.cost K N j r ≤ upper K N k r := by
  have a : ENNReal.ofReal K ^ 3 ≤ ENNReal.ofReal K ^ 4 :=
    pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr hk) (by norm_num)
  exact mul_le_mul' ((pow_le_pow_left' (mul_le_mul_right a 4) j).trans (product hk s))
    (Tree.relax h (Nat.cast_nonneg r))

lemma size (b : Frame V a T) (h : v ≠ y) :
    Fintype.card V ≤ 2 * b.G.edgeFinset.card ∧ 1 ≤ Fintype.card V := by
  have g := Fintype.one_lt_card_iff.mpr ⟨v,y,h⟩
  have q := b.tree.card_edgeFinset
  constructor <;> omega

end
end CoulombR12.PinVolume
