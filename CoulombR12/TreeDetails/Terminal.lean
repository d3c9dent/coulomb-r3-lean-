import CoulombR3.Section3.CountTheorem
import Mathlib.Data.Nat.Choose.Sum

/-! Resampling the outer edge of a terminal comparison leaves one independent stamp difference. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section3.Counting
open SimpleGraph
variable {V : Type} [Fintype V] {D : SimpleGraph V} {m k r h : ℕ} {U z : ℝ}
set_option synthInstance.maxSize 8192

def diff (a : Tags D m) (v : V) :=
  ⌊vertexVariation (tagged D a) v * m⌋₊

lemma rescaled (hm : 0 < m) (i j : Fin m) :
    ⌊|i.val / (m:ℝ) - j.val / (m:ℝ)| * m⌋₊ = Nat.dist i.val j.val := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  rw [←sub_div,abs_div,abs_of_pos mp,div_mul_cancel₀ _ mp.ne']
  rcases le_total i.val j.val with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr e)),neg_sub,
      ←Nat.cast_sub e,Nat.floor_natCast,Nat.dist_eq_sub_of_le e]
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr e)),
    ←Nat.cast_sub e,Nat.floor_natCast,Nat.dist_eq_sub_of_le_right e]

lemma terminal (hm : 0 < m) (a : Tags D m) {x u v : V} (uv : u ≠ v)
    (eq : subNhd (core D) x = {u,v}) (e : D.edgeSet) (ee : e.val = s(x,u)) :
    ∃ i : Fin m, ∀ j : Fin m, diff (update a e j) x = Nat.dist j.val i.val := by
  have hv : D.Adj x v := (doublePrune_le (graph D)).2
    (show (core D).Adj x v from (Finset.mem_filter.mp
      (show v ∈ subNhd (core D) x by simp [eq])).2)
  let f : D.edgeSet := ⟨s(x,v),hv⟩
  have ne : s(x,v) ≠ e.val := by
    rw [ee,Ne,Sym2.eq_iff]
    rintro (⟨_,rfl⟩|⟨rfl,rfl⟩) <;> exact uv rfl
  refine ⟨a f,fun j => ?_⟩
  rw [diff,vertexVariation_eq_pair (tagged D (update a e j)) (v:=x) uv eq,
    stamp_same _ e j _ ne,← ee,stamp_read,update_self]
  change ⌊|j.val / (m:ℝ) - normStamp (tagged D a) f.val| * m⌋₊ = _
  rw [stamp_read,rescaled hm]

end
end CoulombR12.TreeDetails
