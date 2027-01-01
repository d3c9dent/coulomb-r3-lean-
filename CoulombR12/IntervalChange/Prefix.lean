import CoulombR12.Escape.Uniform
import CoulombR12.RankUnits.Derivative

/-! Compatibility of the normalized response with restriction and time units. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalChange
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Critical (dilate)
open Directional
open CoulombR3.Section4.Units (Clock scaled phase scaled_cancel)
open Escape (Margin)
open Exceptional (blockB)
open RankTest (matrix)
variable {Q : Density S} {u : ℝ → R3}
attribute [local irreducible] Density.J
set_option synthInstance.maxSize 8192

lemma move (P : Density T) (h : S ≤ T) (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) :
    (P.shorten h).move a b = P.move a b := by
  have k := ha.1.trans ha.2
  have i : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right h
  have e (t) (ht : t ∈ Icc 0 S) : (P.shorten h).move 0 t = P.move 0 t :=
    Main.characteristic_agrees (Units.valid_physical P (k.trans h)) h
      (Units.valid_physical _ k) ht
  have g := left_mem_Icc.mpr k
  funext z
  let w := P.move a 0 z
  have q : (P.shorten h).move 0 a w = z :=
    (congrFun (e a ha) w).trans (P.inverse_move (i ha) (i g) z)
  calc
    _ = (P.shorten h).move a b ((P.shorten h).move 0 a w) := congrArg _ q.symm
    _ = _ := by rw [(P.shorten h).move_comp g ha hb,e b hb]; exact P.move_comp (i ha) (i g) (i hb) z

lemma response (P : Density T) (h : S ≤ T) (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S)
    (z : PhasePoint) : matrix (P.shorten h) a b z = matrix P a b z := by
  have i : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right h
  by_cases k : b = a
  · subst b
    rw [RankTest.matrix_self _ ha,RankTest.matrix_self _ (i ha)]
  rw [RankTest.matrix_eq _ ha hb k,RankTest.matrix_eq _ (i ha) (i hb) k]
  unfold blockB Exceptional.dPos Exceptional.dFlow
  rw [move P h ha hb]

theorem on_prefix (P : Density T) (h : S ≤ T) (m : Margin P S c) :
    Margin (P.shorten h) S c := by
  intro a ha b hb l z
  rw [response P h ha hb]
  exact m a ha b hb l z

theorem transport (h : Clock b T S) (e : Q.f = scaled b P.f)
    (k : Margin P T c) : Margin Q S c := by
  intro a ha t ht u z
  rw [← RankUnits.normalized h e ha ht]
  exact k _ (h.mem ha) _ (h.mem ht) (mul_le_mul_of_nonneg_left u h.factor.le) _

end
end CoulombR12.IntervalChange
