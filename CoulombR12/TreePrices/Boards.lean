import CoulombR12.TreePrices.Fixed

/-! Sum over both hard sets on compact projections without requiring disjointness. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreePrices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Reduction.Blocks Coordinates.Replay
open Passages Passages.Angles Returns
open Coordinates.Range (Branch)
open TreeVolume (Ed Orientation Away Config assign incoming Held outside)
open MixedPins (Placed)
open Volume (ordinaryLaw constant extent ceiling OrdinaryFees)
open Restriction (sectionCost)
open CoulombR3.Section4.Marginal (Free)
open Integrals (Parameters Sample Witnesses HasFan)
open scoped CoulombR12.Volume
attribute [local irreducible] Density.move Force.go
set_option maxRecDepth 4096

variable {n m r M₀ : ℕ} {a σ c d D M₁ C M K L v : ℝ} {F : FlowData a σ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {Y : ∀ n, Set (State n)}
    {H : Full n} {q₀ : Branch H} {α : Orientation q₀} {root x y : H.verts}
    {B₁ : Route.Frame H.verts a σ} {J₂ J₃ : SimpleGraph H.verts} {J₄ : H.coe.Subgraph}
    {Q Q₀ : Finset (Sym2 H.verts)} {D₀ : Finset (Ed q₀)}
    {anchor : (H.verts → RoughPin) → Icc (-a) σ}
    {E : Set (Config (Ed q₀))}
    (loc : Placed B₁ q₀ root) (tree : q₀.tree.IsTree) (away : Away α root)
    (home : root ∈ J₄.verts) (held : Held tree J₄)
    (area : ∀ j : Ed q₀, j ∈ D₀ ↔ j.val ∈ J₄.edgeSet)
    (field : B₁.B = Window.canonical F.toDensity) (ma : Measurable anchor) (me : MeasurableSet E)
    (lo : 0 ≤ v) (hi : v ≤ 1/18)
    (path : B₁.G.dist x y < 8 → s(x,y) ∈ Q₀)

/-- Four possibilities per tree edge suffice even when one records
both hard sets independently. The choices can overlap. -/
abbrev Boards (q : Branch H) := Ed q → Bool × Bool

lemma boards_count (q : Branch H) :
    Fintype.card (Boards q) ≤ 4 ^ H.edgeSet.ncard := by
  have sub : q.tree ≤ H.coe := restoreBridges_le ..
  have h := (TreeVolume.tr_count (q:=q) sub).2
  simp only [Boards,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool]
  exact pow_le_pow_right₀ (by norm_num) h

def cost (C N : ℝ) (k r : ℕ) :=
  ENNReal.ofReal C ^ k * ENNReal.ofReal (N^(-(5*Tree.d₀) * r))

def amount (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ) :=
  4 * Integrals.factor F C (ceiling w F.base A)

theorem lower (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ) :
    1 ≤ amount F w A C := one_le_mul_of_one_le_of_one_le (by norm_num)
  (Integrals.factor_ge _ _ (le_max_left ..))

lemma total {X : Type} [MeasurableSpace X] (ν : Measure X)
    {E : Set X} (U : Boards q₀ → Set X) (inc : E ⊆ ⋃ i, U i)
    (bound : ∀ i, (U i).Nonempty →
      ν (U i) ≤ Integrals.price F C (ceiling w F.base A) n H.edgeSet.ncard r) :
    ν E ≤ cost (amount F w A C) n H.edgeSet.ncard r := by
  have t (i : Boards q₀) : ν (U i) ≤
      Integrals.price F C (ceiling w F.base A) n H.edgeSet.ncard r := by
    rcases (U i).eq_empty_or_nonempty with z|z
    · rw [z,measure_empty]; exact bot_le
    exact bound i z
  refine (measure_mono inc).trans ((measure_iUnion_le U).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => t i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold cost amount Integrals.price Tree.reserve
  rw [ENNReal.ofReal_mul (by norm_num),mul_pow,mul_assoc]
  apply mul_le_mul_left
  have h : (Fintype.card (Boards q₀) : ℝ≥0∞) ≤ 4 ^ H.edgeSet.ncard := by
    exact_mod_cast boards_count q₀
  simpa using h

end
end CoulombR12.TreePrices
