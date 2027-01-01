import CoulombR12.WordBounds.Histories
import CoulombR3.Section3.WordsAxis

/-! The coefficient independent of the bulk amplitude and the exact log power, for either time order. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}
open Moments (clock spread spread_pos)
variable {C₁ x y : ℝ} {g : ℕ}

def coefficient (T : ℝ) (R k : ℕ) :=
  2 * (max 1 T)^R * (10:ℝ)^(2*R*k)

def wordBound (k : ℕ) (T : Twin P Q) (B : VlasovBackground) (w : Coordinates.Range)
    (A : Settings) (C : ℝ) (I : Full n) (M m : ℕ) :=
  coefficient B.T w.R k * Real.log n ^ (8*w.R*k) * (C*A.A*Real.log n)^I.edgeSet.ncard *
    walkLn w.R I.edgeSet.ncard B.T * (n:ℝ)^(-(m:ℝ)*w.σ) *
      Real.sqrt (scoreAt k w B A T.size (l T) M I * scoreAt k w B A T.size (rgt T) M I)

theorem largeN (B : VlasovBackground) (w : Coordinates.Range) (A : Settings) (cp : 0 < C)
    (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, startCost B.T A.A C n w.R k =
      coefficient B.T w.R k * Real.log n ^ (8*w.R*k) := by
  have tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tend.eventually (eventually_ge_atTop (1/(C*A.A))),
    tend.eventually (eventually_ge_atTop 1)] with n i j
  let N := (n:ℝ)
  change 1/(C*A.A) ≤ Real.log N at i
  change 1 ≤ Real.log N at j
  have l := (div_le_iff₀' (mul_pos cp A.ap)).mp i
  have q : 1 ≤ mixed N := by
    unfold mixed CycleMix.cost
    have t : 1 ≤ Real.log N ^ 2 := by nlinarith
    nlinarith
  change startCost B.T A.A C N w.R k = coefficient B.T w.R k * Real.log N ^ (8*w.R*k)
  unfold startCost coefficient
  rw [max_eq_left (inv_le_one_of_one_le₀ l),mul_one,max_eq_right q]
  unfold mixed CycleMix.cost
  rw [mul_pow,← pow_mul,← pow_mul,show 2*(2*(2*w.R*k)) = 8*w.R*k by ring]
  ring

theorem size_bound (hn : 3 ≤ n) {c : ℝ} (le : c ≤ 1)
    (h : (I.edgeSet.ncard:ℝ) ≤ 200*c*Real.log n) :
    (Set.toFinite I.edgeSet).toFinset.card ≤ 200 * blockCount n := by
  have hp := (log_pos_of_three_le (by exact_mod_cast hn : 3 ≤ (n:ℝ))).le
  have a : (I.edgeSet.ncard:ℝ) ≤ 200 * (blockCount n:ℝ) := by
    refine h.trans (le_trans (mul_le_mul_of_nonneg_right
      (show 200*c ≤ 200 by linarith) hp) ?_)
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  rw [← Set.ncard_eq_toFinset_card]
  exact_mod_cast a

def Both (T : Twin P Q) (B : VlasovBackground) (w : Coordinates.Range)
    (A : Settings) (C : ℝ) (k : ℕ) (I : Full n) (M m : ℕ) :=
  let bound := ENNReal.ofReal (wordBound k T B w A C I M m)
  (∑' j, ∑ W ∈ AdmissibleWalks ⊤ I (regular T B w A) m M j,
      walkWeight T.kE (duration P Q) W) ≤ bound ∧
  (∑' j, ∑ W ∈ AdmissibleWalks ⊤ I (regular T B w A) m M j,
      decreasing T.kE (duration P Q) W) ≤ bound

theorem Two.both (p : Two T D w A H Λ d M ε C k)
    (price : startCost B.T A.A C n w.R k = coefficient B.T w.R k * Real.log n ^ (8*w.R*k))
    (ext : ∀ e ∈ I.edgeSet, outer H e)
    (con : I.Connected) (ne : (Set.toFinite I.edgeSet).toFinset.Nonempty)
    (rank : graphNullity I.spanningCoe ≤ w.R)
    (sz : (Set.toFinite I.edgeSet).toFinset.card ≤ 200 * blockCount n)
    (b₀ m₁ : ℕ) : Both T B w A (base D C) k I b₀ m₁ := by
  have z := p.integral ext con ne rank sz b₀ m₁
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := T.size; omega)
  have pow : (((n:ℝ)^w.σ)⁻¹)^m₁ = (n:ℝ)^(-(m₁:ℝ)*w.σ) := by
    rw [← Real.rpow_neg hp.le,← Real.rpow_mul_natCast hp.le]
    ring_nf
  unfold Both wordBound
  unfold costAt at z
  rw [price,pow] at z
  rw [reverse_sum]
  exact ⟨z,z⟩

end
end CoulombR12.WordBounds
