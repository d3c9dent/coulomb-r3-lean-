import CoulombR12.Exceptional.External

/-! Continue a path from a directory subinterval in both time directions.
Common endpoint positions suffice. The chosen velocities need not match. -/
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


def boundedOn (f : ℝ → R3) (a b L : ℝ) :=
  (∀ t ∈ Icc a b, ‖f t‖ ≤ L) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (f s) (f t) ≤ L*(t-s)

lemma bind {f g : ℝ → R3} (h : boundedOn f a b L) (ab : a ≤ b) (bc : b ≤ c)
    (k : boundedOn g b c L) (m : f b = g b) :
    ∃ F : ℝ → R3, boundedOn F a c L ∧ EqOn F f (Icc a b) ∧ EqOn F g (Icc b c) := by
  let F t := if t ≤ b then f t else g t
  have l : EqOn F f (Icc a b) := fun _ ht => ite_eq_left ht.2
  have r : EqOn F g (Icc b c) := by
    intro t ht
    unfold F
    split
    · have e : t = b := le_antisymm (by assumption) ht.1
      rwa [e]
    · rfl
  refine ⟨F,⟨?_,?_⟩,l,r⟩
  · intro t ht
    rcases le_total t b with e|e
    · rw [l ⟨ht.1,e⟩]
      exact h.1 _ ⟨ht.1,e⟩
    · rw [r ⟨e,ht.2⟩]
      exact k.1 _ ⟨e,ht.2⟩
  · intro s hs t ht st
    rcases le_total t b with e|e
    · rw [l ⟨hs.1,st.trans e⟩,l ⟨ht.1,e⟩]
      exact h.2 _ ⟨hs.1,st.trans e⟩ _ ⟨ht.1,e⟩ st
    rcases le_total b s with u|u
    · rw [r ⟨u,hs.2⟩,r ⟨e,ht.2⟩]
      exact k.2 _ ⟨u,hs.2⟩ _ ⟨e,ht.2⟩ st
    rw [l ⟨hs.1,u⟩,r ⟨e,ht.2⟩]
    apply (dist_triangle _ (f b) _).trans
    have z := k.2 b (left_mem_Icc.mpr bc) t ⟨e,ht.2⟩ e
    rw [←m] at z
    exact (add_le_add (h.2 _ ⟨hs.1,u⟩ _ (right_mem_Icc.mpr ab) u) z).trans_eq (by ring)

lemma continuous_trace {f : ℝ → R3} (tn : 0 ≤ T) (h : boundedOn f 0 T L) :
    ∃ Z ∈ curves L, EqOn Z f (Icc 0 T) := by
  let F t := f (Density.clip tn t)
  have ln := (norm_nonneg _).trans (h.1 _ (left_mem_Icc.mpr tn))
  have l (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (st : s ≤ t) :
      dist (f s) (f t) ≤ L*|s-t| := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr st)]
    exact h.2 _ hs _ ht st
  have g : Lips L F := by
    intro s t
    rw [Real.dist_eq]
    apply le_trans _ (mul_le_mul_of_nonneg_left (clip_dist tn s t) ln)
    rcases le_total (Density.clip tn s : ℝ) (Density.clip tn t : ℝ) with e|e
    · exact l _ _ (Density.clip tn s).property (Density.clip tn t).property e
    rw [dist_comm,abs_sub_comm]
    exact l _ _ (Density.clip tn t).property (Density.clip tn s).property e
  refine ⟨⟨F,g.cont ln⟩,⟨fun t => h.1 _ (Density.clip tn t).property,g⟩,?_⟩
  intro t ht
  change f (Density.clip tn t) = _
  rw [Density.clip_eq tn ht]

def free (P : Density T) (s : ℝ) (z : PhasePoint) (t : ℝ) := (P.move s t z).1

lemma flight_part (P : Density T) (hs : s ∈ Icc 0 T) (hz : ‖z‖ ≤ L)
    (sub : Icc a b ⊆ Icc 0 T) : boundedOn (free P s z) a b (domainSize P L) := by
  refine ⟨fun t ht => (norm_fst_le _).trans (move_bound P hs (sub ht) hz),?_⟩
  intro r hr t ht rt
  have h := P.pos_dist hs (sub ht) (sub hr) ((norm_snd_le _).trans hz)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr rt)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (domain_speed P (hs.1.trans hs.2) ((norm_nonneg _).trans hz)).le (sub_nonneg.mpr rt))

lemma bigger (P : Density T) (tn : 0 ≤ T) (ln : 0 ≤ L) : L ≤ domainSize P L := by
  have := P.m_nonneg
  unfold domainSize
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right zero_le_one)

theorem prolong (P : Density T) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ T)
    (f : ℝ → R3) (h : boundedOn f a b L) :
    ∃ Z ∈ curves (domainSize P L), EqOn Z f (Icc a b) ∧
      EqOn Z (free P a (f a,0)) (Icc 0 a) ∧ EqOn Z (free P b (f b,0)) (Icc b T) := by
  have aa := h.1 a (left_mem_Icc.mpr ab)
  have bb := h.1 b (right_mem_Icc.mpr ab)
  have tn := ha.trans (ab.trans hb)
  have up := bigger P tn ((norm_nonneg _).trans aa)
  have l := flight_part P (show a ∈ Icc 0 T from ⟨ha,ab.trans hb⟩)
    (by simpa [Prod.norm_def] using aa : ‖((f a,0):PhasePoint)‖ ≤ L)
    (Icc_subset_Icc le_rfl (ab.trans hb))
  have r := flight_part P (show b ∈ Icc 0 T from ⟨ha.trans ab,hb⟩)
    (by simpa [Prod.norm_def] using bb : ‖((f b,0):PhasePoint)‖ ≤ L)
    (Icc_subset_Icc (ha.trans ab) le_rfl)
  have k : boundedOn f a b (domainSize P L) :=
    ⟨fun _ x => (h.1 _ x).trans up,fun _ x _ y q =>
      (h.2 _ x _ y q).trans (mul_le_mul_of_nonneg_right up (sub_nonneg.mpr q))⟩
  obtain ⟨F,w,e,g⟩ := bind l ha ab k (by rw [free,P.move_self ⟨ha,ab.trans hb⟩])
  obtain ⟨H,d,i,j⟩ := bind w (ha.trans ab) hb r
    (by rw [g (right_mem_Icc.mpr ab),free,P.move_self ⟨ha.trans ab,hb⟩])
  obtain ⟨Z,z,u⟩ := continuous_trace tn d
  exact ⟨Z,z,fun t ht => (u (Icc_subset_Icc ha hb ht)).trans
      ((i (Icc_subset_Icc ha le_rfl ht)).trans (g ht)),
    fun t ht => (u (Icc_subset_Icc le_rfl (ab.trans hb) ht)).trans
      ((i (Icc_subset_Icc le_rfl ab ht)).trans (e ht)),
    fun t ht => (u (Icc_subset_Icc (ha.trans ab) le_rfl ht)).trans (j ht)⟩

end Application

end Exceptional
end
end CoulombR12
