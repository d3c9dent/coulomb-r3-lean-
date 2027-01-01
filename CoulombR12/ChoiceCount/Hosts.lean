import CoulombR12.ChoiceCount.Records

/-! Counting the hosts by actual spanning trees and chord lists on a fixed set of labels. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChoiceCount
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Coordinates Coordinates.Range Coordinates.Replay
open FirstEquality Counting
variable {N n k m g J : ℕ} {H : Full N} {r : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.J

lemma host_edges (r : Coordinates.Range) (k : ℕ) (S : Set (Fin N)) :
    (hosts r N k S).card ≤ Fintype.card (Trees S) * Fintype.card (Start.Listing S r.g) := by
  let unpack (p : Trees S × Start.Listing S r.g) : Set (Sym2 (Fin N)) :=
    Start.recover (V:=Fin N) ⟨S,p.1,p.2⟩
  have onto : ∀ H ∈ hosts r N k S, ∃ p, unpack p = H.edgeSet := by
    intro H h
    obtain ⟨v,_,p⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨D,l,u⟩ := (describe p.some).2
    subst S
    exact ⟨(D,l),u⟩
  have inj : Set.InjOn (fun H : Full N => H.edgeSet) ↑(hosts r N k S) := by
    intro H h K f e
    have v := (Finset.mem_filter.mp h).2.1.trans (Finset.mem_filter.mp f).2.1.symm
    refine Subgraph.ext v ?_
    funext i j
    exact propext (Set.ext_iff.mp e s(i,j))
  rw [← Fintype.card_prod,← Finset.card_univ,← Finset.card_image_of_injOn inj]
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f:=unpack))
  intro e he
  obtain ⟨H,h,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨p,eq⟩ := onto H h
  exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,eq⟩

lemma host_count (r : Coordinates.Range) (k : ℕ) (S : Set (Fin N)) :
    (hosts r N k S).card ≤ Fintype.card (Trees S) * (2^r.g * (k+1)^(2*r.g)) := by
  rcases (hosts r N k S).eq_empty_or_nonempty with h|⟨H,h⟩
  · simp [h]
  refine (host_edges r k S).trans (Nat.mul_le_mul_left _ ?_)
  simpa only [Start.Listing,SizeAt,pow_zero,mul_one] using
    ((SizeAt.edges (hosts_size h)).opt.vec r.g)

lemma fixed_set (r : Coordinates.Range) (k : ℕ) (S : Set (Fin N)) :
    ∑ H ∈ hosts r N k S, Fintype.card (Record r H) ≤
      Fintype.card (Trees S) * (2^r.g * coeff r * (k+1)^(2*r.g+specDegree r) * 64^k) := by
  have z (H : Full N) (h : H ∈ hosts r N k S) :
      Fintype.card (Record r H) ≤ coeff r * (k+1)^specDegree r * (2^k)^6 := by
    rw [← (Finset.mem_filter.mp h).2.2.1]
    exact records r H
  refine (Finset.sum_le_sum z).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (host_count r k S)).trans_eq ?_
  rw [pow_add,show (2^k:ℕ)^6 = 64^k by rw [pow_right_comm];rfl]
  ring

end
end CoulombR12.ChoiceCount
