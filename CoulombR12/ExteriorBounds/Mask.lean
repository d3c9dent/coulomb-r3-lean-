import CoulombR3.Section3.ExternalSolution

/-! Removing edges internal to the measured set leaves both the exterior equation and the return unchanged. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Sync Reduction.Blocks Exterior
variable {V : Type} [Fintype V] {H D : Support V} {r : Rules V} {k : Kernel V}
    {X : Signal V} {s N α σ ε δ : ℝ}

def outer (H : Support V) (e : Sym2 V) := ∃ v ∈ e, v ∉ H.verts
def restrict (H : Support V) (k : Kernel V) : Kernel V :=
  fun e => if outer H e then k e else 0

omit [Fintype V] in
lemma same {e : Sym2 V} (h : outer H e) : restrict H k e = k e := ite_eq_left h

omit [Fintype V] in
lemma smaller (H : Support V) (k : Kernel V) : restrict H k ≤ k := by
  intro e
  unfold restrict
  split
  · exact le_rfl
  exact fun _ => bot_le

omit [Fintype V] in
lemma meas (H : Support V) (m : ∀ e, Measurable (k e)) (e) :
    Measurable (restrict H k e) := by
  unfold restrict
  split
  · exact m e
  exact measurable_const

lemma use_eq (eq : equation r k s X) : equation r (restrict r.H k) s X := by
  intro i hi t ht
  have fix (j : V) : restrict r.H k s(i,j) = k s(i,j) :=
    same ⟨i,Sym2.mem_mk_left ..,hi⟩
  simp_rw [fix]
  exact eq i hi t ht

lemma use_return (r : Rules V) (k : Kernel V) (X : Signal V) (s : ℝ) :
    returned r k X s = returned r (restrict r.H k) X s := by
  unfold returned
  apply lintegral_congr
  intro t
  apply Finset.sum_congr rfl
  intro i _
  split
  · apply Finset.sum_congr rfl
    intro j _
    split
    · rfl
    rename_i m
    rw [same (show outer r.H s(i,j) from ⟨j,Sym2.mem_mk_right ..,m⟩)]
  rfl

lemma absent {e : Sym2 V} (m : e ∈ D.edgeSet) (a : ¬outer H e)
    (r : Rules V) (k : Kernel V) (s : ℝ) (u : ℕ) :
    wordSum r (restrict H k) s D u = 0 := by
  apply tsum_eq_zero_iff.mpr
  intro l
  apply Finset.sum_eq_zero
  intro W hw
  have h : W.support = D := (Finset.mem_filter.mp hw).2.1
  have z := m
  rw [← h,ForceWalk.support_edgeSet] at z
  obtain ⟨i,rfl⟩ := z
  unfold walkWeight edgeWordWeight
  rw [show (fun t : Fin l → ℝ => (∏ j, restrict H k (W.edges j) (t j)) *
      ENNReal.ofReal (orderedGapProd (List.ofFn t))) = fun _ => 0 by
    funext t
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [restrict,a]),zero_mul]]
  simp

end
end CoulombR12.ExteriorBounds
