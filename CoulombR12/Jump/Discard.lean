import CoulombR12.Jump.Clock

/-! Common exclusions for a hard or ordinary pin. Uniformly discard small pin velocities, endpoint times, and the signed shear strip. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
open Rotation
variable {σ : ℝ} {k : Fork.Leg P} {S : Set R3} {j : R3} {r₁ : SO} {U : Set (R3 × SO)} {Z : ℝ → R3}
variable {ν : Measure RoughPin} {E : Set (R3 × RoughPin)} {W B : ℝ≥0∞}
variable {m : Measure R3} [IsProbabilityMeasure m]

variable {e : RoughPin}

def excluded (T C δ : ℝ) := Route.low (C*δ) ∪ {e : RoughPin | e.1 ∈ Icc 0 δ} ∪
  {e : RoughPin | e.1 ∈ Icc (T-δ) T}

lemma excluded_meas (T C δ : ℝ) : MeasurableSet (excluded T C δ) :=
  (((measurableSet_Icc.preimage measurable_fst).union
    (MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_closedBall))).union
    (measurableSet_Icc.preimage measurable_fst)).union (measurableSet_Icc.preimage measurable_fst)

def early (δ : ℝ) (e : RoughPin) := e.1 ∈ Icc (-δ) 0 ∨ Route.Permit δ e

lemma retained (cp : 1 ≤ C) (dp : 0 < δ) (i : early δ e) (j : e.1 ≤ T)
    (g : e ∉ excluded T C δ) :
    e.1 ∈ Icc δ (T-δ) ∧ C*δ ≤ ‖e.2.2‖ := by
  have a : δ ≤ C*δ := le_mul_of_one_le_left dp.le cp
  have v : C*δ ≤ ‖e.2.2‖ := le_of_not_ge fun l =>
    g (.inl (.inl (.inr ⟨trivial,trivial,mem_closedBall_zero_iff.mpr l⟩)))
  have h : 0 ≤ e.1 := by
    by_contra! q
    have u : e ∈ Route.low δ := i.elim (fun b => Or.inl b) (fun b => Route.early b q dp)
    rcases u with m|m
    · exact g (.inl (.inl (.inl ⟨(neg_le_neg a).trans m.1,m.2⟩)))
    exact g (.inl (.inl (.inr ⟨trivial,trivial,mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp m.2.2).trans a)⟩)))
  exact ⟨⟨le_of_not_ge (fun l => g (.inl (.inr ⟨h,l⟩))),
    le_of_not_ge (fun l => g (.inr ⟨l,j⟩))⟩,v⟩

def loss (a T R C : ℝ) := Route.toll a T R*C + 2*Route.size R

theorem excluded_cost (h : ν ≤ B • FreePin.ref a T R m)
    (j : -a ≤ T) (cp : 0 < C) (rp : 0 < R) (dp : 0 < δ) (u : C*δ ≤ 1) :
    ν (excluded T C δ) ≤ B * ENNReal.ofReal (loss a T R C * δ) := by
  have l := Route.early_cost j rp (mul_pos cp dp) u m
  have w := clock_of rp h
  have k (s t : ℝ) : ν {x | x.1 ∈ Icc s t} ≤ B*ENNReal.ofReal (Route.size R)*
      ENNReal.ofReal (t-s) := by
    rw [←Real.volume_Icc]
    exact w.cost measurableSet_Icc
  have v := k 0 δ
  have q := k (T-δ) T
  rw [sub_zero] at v
  rw [sub_sub_cancel] at q
  have i := h (Route.low (C*δ))
  rw [smul_apply,smul_eq_mul] at i
  refine (measure_union_le ..).trans ((add_le_add
    ((measure_union_le ..).trans (add_le_add (i.trans (mul_le_mul_right l _)) v)) q).trans_eq ?_)
  have e₀ := Route.toll_nn j R
  have := Route.size_nn R
  rw [mul_assoc B,←mul_add,←mul_add,← ENNReal.ofReal_mul this,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  unfold loss
  ring


end
end CoulombR12.Jump
