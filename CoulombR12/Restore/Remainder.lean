import CoulombR12.Restore.Bulk

/-! Remove the true strong neighbours from each row before comparing the two histories. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate)
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ L : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
open Restoration (R Rp bulk_middle trace_middle row in_row self_out count_row)
open Passages Angles
variable {A η ε β : ℝ} {S : Finset (Fin n)} {H : Full n}

def untouched (_w : Coordinates.Range) (B : VlasovBackground) (A η : ℝ)
    (P : GroupSystem n) (i : Fin n) (S : Finset (Fin n)) :=
  ∀ j, i ≠ j → j ∉ S → bulkWeight P B.T A i j ≤ (n:ℝ)^η
def restFee (w : Coordinates.Range) (η N size : ℝ) :=
  (1+size+2*bulkK0 w.β)*R η N

lemma adj_strong : j₀ ∈ strong w B A P i₀ ↔
    i₀ ≠ j₀ ∧ P.N^w.β < bulkWeight P B.T A i₀ j₀ := by
  simp only [strong,bulkStrongNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

lemma oneward (x : Actual B P) (m : Ready w B A η P) (h : i₀ ∉ S)
    (o : untouched w B A η P i₀ S) (bd : w.β ≤ η) (n1 : 1 ≤ (n:ℝ))
    (hu : u ∈ Icc 0 P.t₁) :
    ‖bulkRemainderIntegral B P i₀ S u‖ ≤ restFee w η n S.card := by
  obtain ⟨_,_,_,_,s₀,sys⟩ := x.sys
  have ht : u ∈ Icc 0 s₀ := ⟨hu.1,hu.2.trans_eq sys.2.2.2.1⟩
  let E := strong w B A P i₀
  have hi : i₀ ∉ E := fun v => (adj_strong.mp v).1 rfl
  have both : i₀ ∉ S ∪ E := by simp [h,hi]
  let X := fun G : Finset (Fin n) => bulkRemainderIntegral B P i₀ G u
  have delta (G : Finset (Fin n)) (g : G ⊆ S ∪ E) {Z : Finset (Fin n)}
      (l : ∀ j ∈ S ∪ E, j ∉ G → j ∈ Z ∧ bulkWeight P B.T A i₀ j ≤ (n:ℝ)^η) :
      ‖X G-X (S ∪ E)‖ ≤ Z.card * R η n := by
    let W := (S ∪ E).filter (fun j => j ∉ G)
    have q (j) (hj : j ∈ W) := l j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    have e : i₀ ∉ W := fun p => both (Finset.mem_filter.mp p).1
    unfold X
    rw [bulkRemainderIntegral_eq_add_of_subset sys i₀ g both ht,add_sub_cancel_left]
    refine (norm_integral_bulkPairForce_sum_le sys i₀ W e ht.1 ht.2).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ (fun j hj => m.trace i₀ j
      (fun a => e (a.symm ▸ hj)) (q j hj).2 u hu)).trans (by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card (show W ⊆ Z from fun j hj => (q j hj).1))) (Rp _ (zero_lt_one.trans_le n1)).le)
  have a := delta S Finset.subset_union_left (Z:=E) fun j hj no =>
    ⟨(Finset.mem_union.mp hj).resolve_left no,o j (fun e => both (e.symm ▸ hj)) no⟩
  have b := delta E Finset.subset_union_right (Z:=S) fun j hj no => by
    have ne : i₀ ≠ j := fun e => both (e.symm ▸ hj)
    refine ⟨(Finset.mem_union.mp hj).resolve_right no,?_⟩
    have wgt := le_of_not_gt (fun s => no (adj_strong.mpr ⟨ne,s⟩))
    rw [sys.2.2.2.2.1] at wgt
    exact wgt.trans (Real.rpow_le_rpow_of_exponent_le n1 bd)
  rw [norm_sub_rev] at b
  have p : (E.card:ℝ) ≤ 2*bulkK0 w.β := by exact_mod_cast (m.card i₀).le
  have qr := (norm_sub_le_norm_sub_add_norm_sub (X S) (X (S ∪ E)) (X E)).trans
    (add_le_add (a.trans (mul_le_mul_of_nonneg_right p (Rp _ (zero_lt_one.trans_le n1)).le)) b)
  apply (norm_le_norm_sub_add (X S) (X E)).trans
  apply (add_le_add qr (m.rem i₀ u hu)).trans
  unfold restFee; linarith

end
end CoulombR12.Restore
