import CoulombR12.CycleMix.Central

/-! One active multiplier. When the other edge is nonisolated the square root of the multiplier suffices. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ a b u v s : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

open CoulombR3.Section2.Background
open Passages.Mixed (Control)

structure Active (B : VlasovBackground) (b₀ : Settings) (p : LocalEdge P) : Prop where
  off : ¬Marks.marked B b₀.ψ p
  heavy : P.N^b₀.ζ < Graph.total B b₀ p P.t₁
  iso : Isolated B p b₀.ε
  exact : Graph.total B b₀ p P.t₁ = Dates.mass B b₀ p

namespace History
variable (x : History D w b₀ Λ d M P) (y : History D w b₀ Λ d M P')
include x y
variable (eq : p.initialScale = q.initialScale)
    (z : Active B b₀ p) (z' : ¬Marks.marked B b₀.ψ q)
include eq z z'

theorem bound {a' : ℝ → ℝ} (rad : ∀ t, a' t ≤ Lag.clip B b₀ p t)
    (wk : ¬Isolated B q b₀.ε → ∀ t, a' t ≤ Real.sqrt (Lag.clip B b₀ p t)) :
    pay P.N (Repeat.radius p) (Repeat.radius q) (Icc 0 (min P.t₁ P'.t₁)) a' ≤
      ENNReal.ofReal (5*cost P.N^2*Real.sqrt (Graph.total B b₀ p P.t₁ * Graph.total B b₀ q P'.t₁)) := by
  let E := Icc 0 (min P.t₁ P'.t₁) \ window B b₀ p
  have me : MeasurableSet E := measurableSet_Icc.diff (measurable B b₀ p)
  have l : E ⊆ Icc 0 P.t₁ := sdiff_subset.trans (Icc_subset_Icc_right (min_le_left ..))
  have m : E ⊆ Icc 0 P'.t₁ := sdiff_subset.trans (Icc_subset_Icc_right (min_le_right ..))
  have aw (t) (h : t ∈ E) := h.2
  have base := central_pay x y z.off z' z.iso rad
  have charge : pay P.N (Repeat.radius p) (Repeat.radius q) E a' ≤
      ENNReal.ofReal (4*cost P.N^2*Real.sqrt (Graph.total B b₀ p P.t₁ * Graph.total B b₀ q P'.t₁)) := by
    have left := regular p x.data.setup.h0 le_rfl
    have right := regular q y.data.setup.h0 le_rfl
    by_cases j : Isolated B q b₀.ε
    · exact (pay_const P.hN left right me l m (zero_le_one.trans (Lag.limit_one z.heavy))
        (fun t _ => (rad t).trans (Lag.clip_le z.heavy t))).trans (ENNReal.ofReal_le_ofReal
          (strong_tail x y eq z.off z' z.iso me l m aw j z.exact))
    exact (pay_const P.hN left right me l m (Real.sqrt_nonneg _)
      (fun t _ => (wk j t).trans (Real.sqrt_le_sqrt (Lag.clip_le z.heavy t)))).trans
        (ENNReal.ofReal_le_ofReal (weak_tail x y eq z.off z' z.iso me l m aw j))
  unfold pay
  rw [← lintegral_inter_add_sdiff _ _ (measurable B b₀ p)]
  refine (add_le_add base charge).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end History

end
end CoulombR12.CycleMix
