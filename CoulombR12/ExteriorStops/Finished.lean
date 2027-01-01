import CoulombR12.ExteriorStops.Limits

/-! Group only the first stopped portions, retaining their actual n, rank increment and lower bound on distinct repeated regular edges. Sum over all lengths. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ExteriorStops
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {m R n j l : ℕ}
    {c ε N α σ T C : ℝ} {r : Rules V} {ret : Bool} {W : FullWalk V (l+1)}
set_option synthInstance.maxSize 8192

def finished (r : Rules V) (ret : Bool) (n j m l : ℕ) :=
  (frontier r ret l).filter fun W =>
    (limit r ret W ∨ W.verts 0 ∈ r.H.verts) ∧ W.support.edgeSet.ncard = n ∧
    jump r ret W.support = j ∧ m ≤ (repeats r.reg W).card

def weight (r : Rules V) (ret : Bool) (n j m : ℕ) (k : Kernel V) (s : ℝ) :=
  ∑' l : ℕ, ∑ W ∈ finished r ret n j m l, walkWeight k s W

theorem each_length (q : Ready r R) (k : Kernel V) (s : ℝ) (l n j m : ℕ) :
    ∑ W ∈ finished r ret n j m l, walkWeight k s W ≤
      ∑ D ∈ slice r ret R n j, terms r k s D m (l+1) := by
  let F := finished r ret n j m l
  refine le_trans (b := ∑ W ∈ F, ∑ D ∈ slice r ret R n j, unitBill r k s D m W 1) ?_ ?_
  · apply Finset.sum_le_sum
    intro W hW
    obtain ⟨h,_,e₁,e₂,b⟩ := Finset.mem_filter.mp hW
    have a := (Finset.mem_filter.mp h).2
    have v : W.support ∈ slice r ret R n j :=
      Finset.mem_filter.mpr ⟨support_mem q a,e₁,e₂⟩
    have z : W ∈ AdmissibleWalks ⊤ W.support r.reg m r.M (l+1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,b,(reached_bounds q a).2.1⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun D => unitBill r k s D m W 1)
      (fun _ _ => bot_le) v)
    rw [unitBill,ite_eq_left z,mul_one]
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun D _ => by simpa using unit_sum r k s D m F 1

theorem all_lengths (q : Ready r R) (k : Kernel V) (s : ℝ) (n j m : ℕ) :
    weight r ret n j m k s ≤ massWords r ret R n j k s m := by
  let F := fun l => ∑ D ∈ slice r ret R n j, terms r k s D m l
  apply le_trans (b := ∑' l, F (l+1)) (tsum_le_tsum (each_length q k s · n j m))
  have u : (∑' l, F (l+1)) ≤ ∑' l, F l := by
    rw [tsum_eq_zero_add' (f:=F) CompleteLattice.summable]
    exact le_add_self
  apply u.trans_eq
  unfold F
  rw [Summable.tsum_finsetSum (f := fun D l => terms r k s D m l) (fun _ _ => CompleteLattice.summable)]
  rfl

end
end CoulombR12.ExteriorStops
