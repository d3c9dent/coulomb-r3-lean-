import CoulombR12.Slices.Estimate

/-! Uniform affine charts from a rank condition on a compact set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Slices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r p K c d : ℝ} {x y : E} {A : U →L[ℝ] E} {H D : Set E}
open Shooting

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {S : Type} [MetricSpace S] {f : S × E → R3} {n : ℕ}
    {Q : Set S} {L M : Set (S × E)}

/-- Localize a volume estimate to an open neighbourhood of L. -/
def Charts (n : ℕ) (Q : Set S) (D : Set E) (f : S × E → R3) (L : Set (S × E)) : Prop :=
  ∃ G : Set (S × E), IsOpen G ∧ L ⊆ G ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ s ∈ Q, ∀ p r : ℝ, 0 ≤ p → 0 ≤ r → ∀ (x : E) (H : Set E), MeasurableSet H →
      H ⊆ closedBall x r → (∀ y ∈ H, y ∈ D ∧ (s,y) ∈ G ∧ ‖f (s,y)‖ ≤ p) →
      r^n * volume.real H ≤ C * r ^ Module.finrank ℝ E * p^n

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma Charts.empty : Charts n Q D f ∅ := by
  refine ⟨∅,isOpen_empty,Subset.rfl,0,le_rfl,fun s _ p r _ _ x H _ _ h => ?_⟩
  have e : H = ∅ := eq_empty_of_forall_notMem fun y hy => (h y hy).2.1
  simp [e]

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma Charts.mono (l : L ⊆ M) (m : Charts n Q D f M) : Charts n Q D f L := by
  obtain ⟨G,g,b,c⟩ := m
  exact ⟨G,g,l.trans b,c⟩

omit [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
lemma Charts.union (l : Charts n Q D f L) (m : Charts n Q D f M) :
    Charts n Q D f (L ∪ M) := by
  obtain ⟨G,g,u,A,a,h⟩ := l
  obtain ⟨W,w,v,B,b,k⟩ := m
  refine ⟨G ∪ W,g.union w,union_subset_union u v,A+B,add_nonneg a b,?_⟩
  intro s hs p r hp hr x H hm sub t
  let I := H ∩ Prod.mk s ⁻¹' G
  let J := H ∩ Prod.mk s ⁻¹' W
  have z : H = I ∪ J :=
    Subset.antisymm (fun y e => (t y e).2.1.imp (fun i => ⟨e,i⟩) (fun j => ⟨e,j⟩))
      (union_subset inter_subset_left inter_subset_left)
  have cm : Continuous (Prod.mk s : E → S × E) := continuous_const.prodMk continuous_id
  have i := h s hs p r hp hr x I (hm.inter (g.preimage cm).measurableSet)
    (inter_subset_left.trans sub) (fun y e => ⟨(t y e.1).1,e.2,(t y e.1).2.2⟩)
  have j := k s hs p r hp hr x J (hm.inter (w.preimage cm).measurableSet)
    (inter_subset_left.trans sub) (fun y e => ⟨(t y e.1).1,e.2,(t y e.1).2.2⟩)
  rw [z,add_mul,add_mul]
  apply (mul_le_mul_of_nonneg_left (measureReal_union_le I J) (pow_nonneg hr n)).trans
  rw [mul_add]
  exact add_le_add i j

/-- Only the rank at the limiting compact set is required.
D can include time endpoints, and the derivative is relative to D. -/
theorem charts {J : S × E → E →L[ℝ] R3}
    (co : Convex ℝ D) (c : IsCompact L)
    (dif : ∀ s ∈ Q, ∀ y ∈ D, HasFDerivWithinAt (fun y => f (s,y)) (J (s,y)) D y)
    (cts : ∀ a ∈ L, ContinuousWithinAt J (Q ×ˢ D) a)
    (rk : ∀ a ∈ L, n ≤ rank (J a)) : Charts n Q D f L := by
  refine c.induction_on (p:=Charts n Q D f) Charts.empty
    (fun _ _ => Charts.mono) (fun _ _ => Charts.union) ?_
  intro a ha
  let V := EuclideanSpace ℝ (Fin n)
  have dim : Module.finrank ℝ V = n := by simp [V]
  obtain ⟨A,K,k,i⟩ := directions (U:=V) (J a) (dim.le.trans (rk a ha))
  obtain ⟨δ,hδ,h⟩ := continuousWithinAt_iff.mp (cts a ha) (1/(2*K*(1+‖A‖))) (by positivity)
  let G := ball a δ
  let C := (4*K) ^ n * (1+‖A‖) ^ Module.finrank ℝ E * volume.real (ball (0:E) 1)
  refine ⟨G,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ),G,isOpen_ball,Subset.rfl,
    C,by unfold C; positivity,?_⟩
  intro s hs p r hp hr x H hm sub t
  let W := D ∩ ball a.2 δ
  rcases H.eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]; unfold C; positivity
  have ht (y : E) (hy : (s,y) ∈ G) : dist s a.1 < δ ∧ dist y a.2 < δ :=
    max_lt_iff.mp (by simpa only [G,mem_ball,Prod.dist_eq] using hy)
  have j : dist s a.1 < δ := (ht z (t z hz).2.1).1
  have e := estimate (f:=fun y => f (s,y)) (L':=fun y => J (s,y)) k i
    (show Convex ℝ W from co.inter (convex_ball _ _))
    (fun y hy => (dif s hs y hy.1).mono inter_subset_left)
    (fun y hy => by
      rw [← dist_eq_norm]
      apply le_of_lt (h (show (s,y) ∈ Q ×ˢ D from ⟨hs,hy.1⟩) _)
      rw [Prod.dist_eq]; exact max_lt j hy.2)
    hr hp hm sub (fun y hy => ⟨⟨(t y hy).1,(ht y (t y hy).2.1).2⟩,(t y hy).2.2⟩)
  rw [dim] at e
  exact e

end
end CoulombR12.Slices
