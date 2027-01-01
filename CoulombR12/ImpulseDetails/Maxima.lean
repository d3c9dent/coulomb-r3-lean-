import CoulombR12.ImpulseDetails.Variation

/-! Y is the actual maximal speed separation. The force term is the integral of the instantaneous maximum, before any time estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ImpulseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {k k₀ : ℕ} {S : GroupSystem k} {P : TestGroup k}
  {a b d t r s u c Y g U M C L G A E Q : ℝ}
  {i j : Fin k} {B : Set ℝ}

/-- The finite product norm is the maximum of the pair distances. -/
def spread (x : Fin k → ℝ → R3) (t : ℝ) :=
  ‖fun ij : Fin k × Fin k => x ij.1 t - x ij.2 t‖

def size (S : GroupSystem k) := sSup (spread S.u '' S.J)

def work (S : GroupSystem k) :=
  ∫ t in S.t₀..S.t₁, spread S.F t + ∑ i, ‖S.B i t‖

theorem below (x : Fin k → ℝ → R3) (i j : Fin k) (t : ℝ) :
    ‖x i t - x j t‖ ≤ spread x t :=
  norm_le_pi_norm (fun ij : Fin k × Fin k => x ij.1 t - x ij.2 t) (i,j)

theorem above {x : Fin k → ℝ → R3} (h : 0 ≤ C)
    (m : ∀ i j, ‖x i t - x j t‖ ≤ C) : spread x t ≤ C :=
  (pi_norm_le_iff_of_nonneg h).mpr fun ij => m ij.1 ij.2

theorem spread_int {x : Fin k → ℝ → R3} (m : ∀ i, IntervalIntegrable (x i) volume a b) :
    IntervalIntegrable (spread x) volume a b := by
  unfold spread
  apply IntervalIntegrable.norm
  rw [intervalIntegrable_iff,IntegrableOn,integrable_pi_iff]
  exact fun p => intervalIntegrable_iff.mp ((m p.1).sub (m p.2))

theorem spread_c {x : Fin k → ℝ → R3} (m : ∀ i, ContinuousOn (x i) B) :
    ContinuousOn (spread x) B :=
  (show ContinuousOn (fun t (p : Fin k × Fin k) => x p.1 t - x p.2 t) B from
    continuousOn_pi.mpr fun p => (m p.1).sub (m p.2)).norm

theorem size_le (S : GroupSystem k) {t : ℝ} (ht : t ∈ S.J) : spread S.u t ≤ size S :=
  le_csSup (isCompact_Icc.bddAbove_image (spread_c S.hu_cont)) ⟨_,ht,rfl⟩

theorem size_nn (S : GroupSystem k) : 0 ≤ size S :=
  (norm_nonneg _).trans (size_le S (left_mem_Icc.mpr S.ht))

theorem work_nn (S : GroupSystem k) : 0 ≤ work S :=
  intervalIntegral.integral_nonneg S.ht fun _ _ =>
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem attained (S : GroupSystem k) (kp : 0 < k) :
    ∃ t ∈ S.J, ∃ i j, ‖S.u i t - S.u j t‖ = size S := by
  obtain ⟨t,ht,b⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr S.ht)
    (spread_c S.hu_cont)
  have e : spread S.u t = size S := (size_le S ht).antisymm
    (csSup_le ⟨_,t,ht,rfl⟩ (by rintro _ ⟨a,ha,rfl⟩; exact b ha))
  let i : Fin k := ⟨0,kp⟩
  let f := fun p : Fin k × Fin k => ‖S.u p.1 t - S.u p.2 t‖
  obtain ⟨p,_,m⟩ := Finset.exists_max_image Finset.univ f ⟨(i,i),Finset.mem_univ _⟩
  refine ⟨t,ht,p.1,p.2,?_⟩
  rw [← e]
  exact (below ..).antisymm (above (norm_nonneg _) fun i j => m (i,j) (Finset.mem_univ _))

end
end CoulombR12.ImpulseDetails
