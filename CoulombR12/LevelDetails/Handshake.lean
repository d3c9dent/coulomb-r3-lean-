import CoulombR12.LevelDetails.Degrees

/-! The signed degree identity for the subgraph cut off at level b, and the tree handshaking formula on its actual vertex set. -/
open Function
open scoped BigOperators Classical
open CoulombR3
namespace CoulombR12.LevelDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {z root x : V} {b : ℕ}
set_option synthInstance.maxSize 8192

theorem signed (h : T.IsTree) (z : V) (bp : 1 ≤ b) :
    (∑ v ∈ ballV T z b, ((degree T z b v : ℤ) - 2)) = -2 := by
  have a : (∑ v ∈ interiorV T z b, ((degree T z b v : ℤ)-2)) =
      ∑ v ∈ interiorV T z b, ((T.degree v : ℤ)-2) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [full h hv]
  have d : (∑ v ∈ treeLevel T z b, ((degree T z b v : ℤ)-2)) =
      ∑ _v ∈ treeLevel T z b, (-1:ℤ) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [leaf h bp hv]
    norm_num
  have c := treeLevel_card_formula T h z b bp
  rw [union,Finset.sum_union (separated T z b),a,d,Finset.sum_const,nsmul_eq_mul]
  unfold interiorV
  omega

theorem total (h : T.IsTree) (z : V) (bp : 1 ≤ b) :
    (∑ v ∈ ballV T z b, degree T z b v) = 2 * ((ballV T z b).card - 1) := by
  have a := signed h z bp
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Nat.cast_sum] at a
  omega

theorem at_least_two (h : T.IsTree) (bp : 1 ≤ b) (r : b ≤ T.dist z root) :
    2 ≤ (ballV T z b).card := by
  have a : z ∈ interiorV T z b := mem_filter.mpr ⟨mem_univ _,by simpa using (show 0 < b from bp)⟩
  have p := card_pos.mpr (show (interiorV T z b).Nonempty from ⟨z,a⟩)
  have q := card_pos.mpr (treeLevel_nonempty_of_le T h z root b r)
  rw [union,card_union_of_disjoint (separated T z b)]
  omega

theorem positive (h : T.IsTree) (bp : 1 ≤ b) (r : b ≤ T.dist z root)
    (x : V) (hx : x ∈ ballV T z b) : 1 ≤ degree T z b x := by
  rw [union,mem_union] at hx
  rcases hx with i|i
  · rw [full h i]
    have c : T.dist z x < b := (mem_filter.mp i).2
    have nr : root ≠ x := by intro e;rw [e] at r;omega
    obtain ⟨p⟩ := h.connected x root
    cases p with
    | nil => exact (nr rfl).elim
    | @cons _ y _ u _ =>
      rw [←card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨y,(T.mem_neighborFinset x y).mpr u⟩
  · exact (leaf h bp i).ge

end
end CoulombR12.LevelDetails
