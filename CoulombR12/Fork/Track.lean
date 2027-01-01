import CoulombR12.Exceptional.Rank.Grid
import CoulombR12.Launch.Velocity

/-! Ordinary branches in Section 5. A bounded monotone function controls the total variation of the parent velocity. No pointwise acceleration bound is needed. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}

structure Parent (T D : ℝ) (X : ℝ → PhasePoint) : Prop where
  nn : 0 ≤ D
  cont : Continuous X
  speed : ∀ t ∈ Icc 0 T, ‖(X t).2‖ ≤ D
  step : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
    (X t).1 - (X s).1 = ∫ u in s..t, (X u).2
  budget : ∃ A : ℝ → ℝ, ∀ s ∈ Icc 0 T, A s ∈ Icc 0 D ∧
    ∀ t ∈ Icc 0 T, s ≤ t → dist (X t).2 (X s).2 ≤ A t - A s

def clock (P : Density T) (A : ℝ → ℝ) (s : ℝ) := A s+P.M*s

theorem combined (P : Density T) (ht : t ∈ Icc 0 T) (z : PhasePoint)
    (h : Parent T D X) :
    ∃ A : ℝ → ℝ, ∀ a ∈ Icc 0 T, A a ∈ Icc 0 (D + P.M*T) ∧
      ∀ b ∈ Icc 0 T, a ≤ b →
        dist ((P.move t b z).2-(X b).2) ((P.move t a z).2-(X a).2) ≤ A b - A a := by
  obtain ⟨A,hA⟩ := h.budget
  refine ⟨clock P A,?_⟩
  intro a ha
  obtain ⟨l,g⟩ := hA a ha
  refine ⟨⟨add_nonneg l.1 (mul_nonneg P.m_nonneg ha.1),
    add_le_add l.2 (mul_le_mul_of_nonneg_left ha.2 P.m_nonneg)⟩,?_⟩
  intro b hb ab
  have i := move_vel P ht ha hb z
  rw [abs_of_nonneg (sub_nonneg.mpr ab)] at i
  exact (dist_sub_sub_le ..).trans ((add_le_add i (g b hb ab)).trans_eq (by unfold clock; ring))

def distance (P : Density T) (t : ℝ) (z : PhasePoint) (X : ℝ → PhasePoint) (x : R3) (a : ℝ) :=
  (P.move t a z).1 - ((X a).1 + x)

lemma step (h : Parent T D X) (ht : t ∈ Icc 0 T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    distance P t z X x b - distance P t z X x a =
      ∫ u in a..b, ((P.move t u z).2 - (X u).2) := by
  rw [intervalIntegral.integral_sub ((P.curve_cont t z).snd.intervalIntegrable _ _)
    (h.cont.snd.intervalIntegrable _ _),← P.pos_step ht ha hb,← h.step a ha b hb]
  unfold distance
  abel

end
end CoulombR12.Fork
