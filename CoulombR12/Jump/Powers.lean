import CoulombR12.Route.Loss

/-! Bookkeeping for a bounded number of terms in a single short-path integral. Exponents are added at products and maximized at sums. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


variable {f g : ℝ → ℝ≥0∞} {s t : ℝ}

def Order (s : ℝ) (f : ℝ → ℝ≥0∞) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℝ in atTop, f N ≤ ENNReal.ofReal (C*N^s)

namespace Order

theorem const (c : ℝ≥0∞) (b : c ≠ ⊤) : Order 0 (fun _ => c) :=
  ⟨c.toReal,ENNReal.toReal_nonneg,Eventually.of_forall fun N => by
    rw [Real.rpow_zero,mul_one,ENNReal.ofReal_toReal b]⟩

theorem num (c : ℝ) : Order 0 (fun _ => ENNReal.ofReal c) :=
  const _ ENNReal.ofReal_ne_top

theorem coeff (c s : ℝ) : Order s (fun N : ℝ => ENNReal.ofReal (c*N^s)) := by
  refine ⟨max c 0,le_max_right ..,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N h
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..)
    (Real.rpow_nonneg h.le _))

theorem power (s : ℝ) : Order s (fun N : ℝ => ENNReal.ofReal (N^s)) := by
  simpa using coeff 1 s

theorem congr (a : Order s f) (b : ∀ᶠ N in atTop, f N = g N) : Order s g := by
  obtain ⟨C,p,h⟩ := a
  exact ⟨C,p,(h.and b).mono fun _ v => v.2.symm.le.trans v.1⟩

theorem mul (a : Order s f) (b : Order t g) : Order (s+t) (fun N => f N*g N) := by
  obtain ⟨C,p,h⟩ := a
  obtain ⟨D,q,i⟩ := b
  refine ⟨C*D,mul_nonneg p q,?_⟩
  filter_upwards [h,i,eventually_gt_atTop (0:ℝ)] with N l r n
  refine (mul_le_mul' l r).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),Real.rpow_add n]
  congr 1
  ring

theorem weaken (a : Order s f) (h : s ≤ t) : Order t f := by
  obtain ⟨C,p,j⟩ := a
  refine ⟨C,p,?_⟩
  filter_upwards [j,eventually_ge_atTop (1:ℝ)] with N l n
  exact l.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le n h) p))

theorem add (a : Order s f) (b : Order t g) : Order (max s t) (fun N => f N+g N) := by
  obtain ⟨C,p,h⟩ := a.weaken (le_max_left s t)
  obtain ⟨D,q,i⟩ := b.weaken (le_max_right s t)
  refine ⟨C+D,add_nonneg p q,?_⟩
  filter_upwards [h,i,eventually_gt_atTop (0:ℝ)] with N l r n
  exact (add_le_add l r).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul])

theorem absorb (a : Order s f) (h : s < t) :
    ∀ᶠ N : ℝ in atTop, f N ≤ ENNReal.ofReal (N^t) := by
  obtain ⟨C,p,j⟩ := a
  exact (j.and (Route.constants C p h)).mono
    fun _ i => i.1.trans (ENNReal.ofReal_le_ofReal i.2)

theorem density (A q : ℝ) (an : 0 ≤ A) (p : 0 < s) : Order s (Route.major A q) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [Route.absorb A q an p] with N h
  rw [Real.rpow_zero,mul_one] at h
  rw [one_mul]
  exact ENNReal.ofReal_le_ofReal h

end Order


end
end CoulombR12.Jump
