import CoulombR3.Section3.WordsWalk

/-! A centre for each cell of an edge. The factor is needed once per occupied cell, independently of the number of repeats. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Repetition
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
variable {V : Type*} {E : Type*} {J : ℕ} {s : ℝ}

structure Cells (E : Type*) (J : ℕ) where
  pivot : E → ℝ
  tile : E → ℝ → Fin J
  centre : E → Fin J → ℝ
  factor : E → ℝ
  floor : ∀ e, 1 ≤ factor e
  radius : E → ℝ → ℝ
  measurable : ∀ e, Measurable (radius e)
  local_le : ∀ e x, |x - centre e (tile e x)| ≤ radius e x
  far_le : ∀ e x, |x - pivot e| ≤ factor e * radius e x

namespace Cells
variable (c : Cells E J)

def deviation (p : ℝ × E × Bool) := |p.1 - c.centre p.2.1 (c.tile p.2.1 p.1)|
def key (p : ℝ × E × Bool) := (p.2.1,c.tile p.2.1 p.1)
def charge (F : Finset (E × Fin J)) := ∏ i ∈ F, c.factor i.1

lemma nonneg (e : E) (x : ℝ) : 0 ≤ c.radius e x := (abs_nonneg _).trans (c.local_le e x)
lemma one_le (F : Finset (E × Fin J)) : 1 ≤ c.charge F :=
  Finset.one_le_prod₀ (fun _ _ => c.floor _)
lemma charge_eq (F : Finset E) :
    c.charge (F ×ˢ Finset.univ) = ∏ e ∈ F, c.factor e ^ J := by
  unfold charge
  rw [Finset.prod_product]
  simp

lemma same {p q : ℝ × E × Bool} (e : c.key p = c.key q) (h : c.deviation q ≤ c.deviation p) :
    |q.1 - c.centre p.2.1 (c.tile p.2.1 p.1)| ≤ c.deviation p := by
  have m := congrArg (fun a => c.centre a.1 a.2) e
  change |q.1 - c.centre q.2.1 (c.tile q.2.1 q.1)| ≤ _ at h
  exact (congrArg (fun a => |q.1 - a|) m).le.trans h

end Cells

end
end CoulombR12.Repetition
