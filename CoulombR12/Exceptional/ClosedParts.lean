import CoulombR12.Exceptional.Approximate

/-! Cut a closed interval around a bounded number of bad windows.
Enlargement avoids using an impulse estimate at a bad endpoint.
Empty complementary pieces are removed, singleton pieces are allowed. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Application
variable {D b : ℝ} {Z : Curve} {Y : ℝ → PhasePoint} {I : Set ℝ} {z : PhasePoint}
    {m n k : ℕ}
attribute [local irreducible] Density.move


private def region (a b r : ℝ) (J : Fin m → ℝ × ℝ) (σ : Fin m → Bool) : Set ℝ :=
  Icc a b ∩ ⋂ i, if σ i then Iic ((J i).1-r) else Ici ((J i).2+r)

private lemma whole {F : Set ℝ} (h : IsCompact F) (k : F.OrdConnected)
    (f : F.Nonempty) : Icc (sInf F) (sSup F) = F := by
  exact Subset.antisymm (k.out (h.sInf_mem f) (h.sSup_mem f)) fun _ x =>
    ⟨csInf_le h.bddBelow x,le_csSup h.bddAbove x⟩

theorem cut (T a b : ℝ) (I : Set ℝ) (rp : 0 < r) (h : CoveredByIntervals I n r) :
    ∃ m ≤ 2^n, ∃ u v : Fin m → ℝ,
      (∀ i, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b) ∧
      (∀ i, Disjoint (Icc (u i) (v i)) I) ∧
      (times T).real (Icc a b \ ⋃ i, Icc (u i) (v i)) ≤ n*(3*r) := by
  obtain ⟨k,J,kn,s,w⟩ := h
  let f := region a b r J
  let ι := {σ : Fin k → Bool // (f σ).Nonempty}
  let m := Fintype.card ι
  let e := (Fintype.equivFin ι).symm
  have num : m ≤ 2^n := by
    have z := Fintype.card_subtype_le (fun σ : Fin k → Bool => (f σ).Nonempty)
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at z
    exact z.trans (Nat.pow_le_pow_right (by decide) kn)
  let H := fun i : Fin m => f (e i).1
  have hc (i) : IsCompact (H i) := by
    refine isCompact_Icc.inter_right (isClosed_iInter fun j => ?_)
    split <;> simp only [isClosed_Iic,isClosed_Ici]
  have ho (i) : (H i).OrdConnected := by
    refine ordConnected_Icc.inter (ordConnected_iInter fun j => ?_)
    split <;> first | exact ordConnected_Iic | exact ordConnected_Ici
  have hne (i) : (H i).Nonempty := (e i).2
  have he (i) : Icc (sInf (H i)) (sSup (H i)) = H i := whole (hc i) (ho i) (hne i)
  refine ⟨m,num,fun i => sInf (H i),fun i => sSup (H i),?_,?_,?_⟩
  · intro i
    have lo := (hc i).sInf_mem (hne i)
    have hi := (hc i).sSup_mem (hne i)
    exact ⟨lo.1.1,le_csSup (hc i).bddAbove lo,hi.1.2⟩
  · intro i
    rw [he,disjoint_left]
    intro x hx xx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (w xx)
    have g := mem_iInter.mp hx.2 j
    split at g
    · change x ≤ _ at g
      linarith [hj.1]
    · change _ ≤ x at g
      linarith [hj.2]
  · let G (i : Fin k) := Icc ((J i).1-r) ((J i).2+r)
    have sub : (Icc a b \ ⋃ i, Icc (sInf (H i)) (sSup (H i))) ⊆ ⋃ j, G j := by
      intro x hx
      by_contra h
      let σ : Fin k → Bool := fun j => decide (x ≤ (J j).1-r)
      have y : x ∈ f σ := by
        refine ⟨hx.1,mem_iInter.mpr fun i => ?_⟩
        have no : x ∉ G i := fun hh => h (mem_iUnion.mpr ⟨i,hh⟩)
        simp only [σ,decide_eq_true_eq]
        split
        · assumption
        · exact le_of_not_ge fun g => no ⟨le_of_not_ge (by assumption),g⟩
      obtain ⟨i,eq⟩ := e.surjective (⟨σ,⟨x,y⟩⟩ : ι)
      apply hx.2
      exact mem_iUnion.mpr ⟨i,by rw [he]; unfold H; rw [eq]; exact y⟩
    refine ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le _)).trans ?_
    have size (i : Fin k) : (times T).real (G i) ≤ 3*r :=
      (time_Icc _ _ _ (by linarith [(s i).1] : (J i).1 - r ≤ (J i).2 + r)).trans
        (by linarith [(s i).2])
    refine (Finset.sum_le_sum (fun i _ => size i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    gcongr

end Application

end Exceptional
end
end CoulombR12
