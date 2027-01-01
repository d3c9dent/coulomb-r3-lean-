import CoulombR12.TreeRecords.Boxes

/-! Uniform finite branching on every same-time grid pass, in both directions, and on the right record of a leaf. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TreeRecords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}

variable {M : TestGroup k → Prop}

def radius (k : ℕ) (C L : ℝ) := max 6 (stability k C L + 2)
def choices (k : ℕ) (C L : ℝ) := (2 * radius k C L + 3)^(6*k)

theorem radius_six (k : ℕ) (C L : ℝ) : 6 ≤ radius k C L := le_max_left ..
theorem radius_pos (k : ℕ) (C L : ℝ) : 0 < radius k C L :=
  lt_of_lt_of_le (by norm_num) (radius_six k C L)
theorem choices_one (k : ℕ) (C L : ℝ) : 1 ≤ choices k C L :=
  one_le_pow₀ (by linarith [radius_pos k C L])

theorem pass (ap : 0 < a) (dp : 0 < d) (bp : 0 < b) (ad : a ≤ 2*d)
    (same : ∀ X, M X → ∀ Y, M Y → record X a b t = record Y a b t)
    (C L : ℝ) :
    Fits M (fun X => record X d b t) (choices k C L) := by
  have h := radius_six k C L
  refine series dp bp (radius_pos k C L).le (fun X x Y y i => ?_)
  obtain ⟨l,r⟩ := close ap bp (same X x Y y) i
  refine ⟨l.trans ?_,r.trans (mul_le_mul_of_nonneg_right (by linarith) bp.le)⟩
  calc
    _ ≤ (2*d)*(3*b) := by gcongr
    _ = 6*(d*b) := by ring
    _ ≤ _ := by gcongr

theorem leaf_exit (hk : 0 < k) (cp : 0 ≤ C) (bp : 0 < b)
    (ap : 0 < a) (au : a ≤ 1) (cd : c ≤ d) (len : d-c ≤ a)
    (all : ∀ X, M X → IsNetGroup B.E B.L0 B.C0 B.Emax b N s f X ∧
      Icc c d ⊆ X.J ∧ a^2*scaleB X.toGroupSystem c d ≤ C)
    (same : ∀ X, M X → ∀ Y, M Y → record X a b c = record Y a b c) :
    Fits M (fun X => record X a b d) (choices k C B.L0) := by
  refine series ap bp (radius_pos k C B.L0).le (fun X x Y y i => ?_)
  obtain ⟨u,l,p⟩ := all X x
  obtain ⟨v,r,q⟩ := all Y y
  obtain ⟨w,_,e⟩ := (stable hk u v ap l r p q cp bp au cd len
    (same X x Y y) d (right_mem_Icc.mpr cd)).2 i
  have z : stability k C B.L0+2 ≤ radius k C B.L0 := le_max_right ..
  refine ⟨w.trans ?_,e.trans (mul_le_mul_of_nonneg_right z bp.le)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end CoulombR12.TreeRecords
