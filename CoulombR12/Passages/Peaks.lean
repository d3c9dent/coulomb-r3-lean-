import CoulombR3.Section2.PulseMain

/-! Earliest passage, primary and secondary heights. The secondary
maximum is taken over BOTH dates. A zero default covers short prefixes. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
variable {T L N Q C D A M R G p q a b s t u η ε τ ℓ r d : ℝ} {P : IsolatedPair}
    {m n k : ℕ} {E I : Set ℝ}

variable {f : ℝ → ℝ} {c : ℝ}

def first (f : ℝ → ℝ) (s : ℝ) := sInf (Icc 0 s ∩ f ⁻¹' {sInf (f '' Icc 0 s)})
def height (N Q : ℝ) (f : ℝ → ℝ) (t : ℝ) := (N * f t ^ 2 * Q)⁻¹
def peak (N Q : ℝ) (f : ℝ → ℝ) (s : ℝ) := height N Q f (first f s)
def separated (s ℓ : ℝ) := (Icc 0 s ×ˢ Icc 0 s) ∩ {z | ℓ ≤ |z.1-z.2|}
def heights (N Q : ℝ) (f : ℝ → ℝ) (s ℓ : ℝ) :=
  insert 0 ((fun z => min (height N Q f z.1) (height N Q f z.2)) '' separated s ℓ)
def second (N Q : ℝ) (f : ℝ → ℝ) (s ℓ : ℝ) := sSup (heights N Q f s ℓ)

theorem first_spec (sc : 0 ≤ s) (fc : ContinuousOn f (Icc 0 s)) :
    first f s ∈ Icc 0 s ∧ (∀ t ∈ Icc 0 s, f (first f s) ≤ f t) ∧
      ∀ t ∈ Icc 0 s, f t ≤ f (first f s) → first f s ≤ t := by
  have k := isCompact_Icc.image_of_continuousOn fc
  let I := Icc 0 s ∩ f ⁻¹' {sInf (f '' Icc 0 s)}
  have i : IsCompact I :=
    isCompact_Icc.of_isClosed_subset
      (fc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨r,m,e⟩ := k.sInf_mem ((nonempty_Icc.mpr sc).image f)
  have z : first f s ∈ I := i.sInf_mem ⟨r,m,e⟩
  have h : f (first f s) = sInf (f '' Icc 0 s) := z.2
  have l (t) (ht : t ∈ Icc 0 s) : f (first f s) ≤ f t :=
    h.trans_le (csInf_le k.bddBelow (mem_image_of_mem f ht))
  exact ⟨z.1,l,fun t ht u => csInf_le i.bddBelow ⟨ht,(u.antisymm (l t ht)).trans h⟩⟩

structure Trace (N Q : ℝ) (f : ℝ → ℝ) (s : ℝ) : Prop where
  count : 0 < N
  speed : 0 < Q
  time : 0 ≤ s
  cont : ContinuousOn f (Icc 0 s)
  pos : ∀ t ∈ Icc 0 s, 0 < f t

namespace Trace
variable (H : Trace N Q f s)
include H

theorem first_mem : first f s ∈ Icc 0 s := (first_spec H.time H.cont).1
theorem minimum (ht : t ∈ Icc 0 s) : f (first f s) ≤ f t := (first_spec H.time H.cont).2.1 t ht
theorem hpos (ht : t ∈ Icc 0 s) : 0 < height N Q f t := by
  unfold height
  positivity [H.count,H.speed,H.pos t ht]

theorem maximum (ht : t ∈ Icc 0 s) : height N Q f t ≤ peak N Q f s := by
  have p := H.pos _ H.first_mem
  exact inv_anti₀ (by positivity [H.count,H.speed] : 0 < N * f (first f s)^2 * Q) (by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le (H.minimum ht) _) H.count.le) H.speed.le)

theorem cont_height : ContinuousOn (height N Q f) (Icc 0 s) :=
  ((continuousOn_const.mul (H.cont.pow 2)).mul continuousOn_const).inv₀
    fun t ht => (mul_pos (mul_pos H.count (pow_pos (H.pos t ht) _)) H.speed).ne'

theorem compact (ℓ : ℝ) : IsCompact (heights N Q f s ℓ) := by
  have k : IsCompact (separated s ℓ) := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  exact (k.image_of_continuousOn
    ((H.cont_height.comp continuous_fst.continuousOn (show MapsTo Prod.fst (separated s ℓ) (Icc 0 s) from fun _ z => z.1.1)).inf
      (H.cont_height.comp continuous_snd.continuousOn (show MapsTo Prod.snd (separated s ℓ) (Icc 0 s) from fun _ z => z.1.2)))).insert 0

theorem nonneg (ℓ : ℝ) : 0 ≤ second N Q f s ℓ :=
  le_csSup (H.compact ℓ).bddAbove (mem_insert _ _)

theorem pair (ht : t ∈ Icc 0 s) (hu : u ∈ Icc 0 s) (e : ℓ ≤ |t-u|) :
    min (height N Q f t) (height N Q f u) ≤ second N Q f s ℓ :=
  le_csSup (H.compact ℓ).bddAbove
    (mem_insert_of_mem _ ⟨(t,u),⟨⟨ht,hu⟩,e⟩,rfl⟩)

theorem away (ht : t ∈ Icc 0 s) (e : ℓ ≤ |t-first f s|) :
    height N Q f t ≤ second N Q f s ℓ := by
  have j := H.pair ht H.first_mem e
  exact (le_min le_rfl (H.maximum ht)).trans j

theorem attained (p : 0 < second N Q f s ℓ) :
    ∃ t ∈ Icc 0 s, ∃ u ∈ Icc 0 s, ℓ ≤ |t-u| ∧
      min (height N Q f t) (height N Q f u) = second N Q f s ℓ := by
  have m : second N Q f s ℓ ∈ heights N Q f s ℓ :=
    (H.compact ℓ).sSup_mem (insert_nonempty ..)
  rcases m with h|⟨z,h,e⟩
  · exact (p.ne' h).elim
  · exact ⟨_,h.1.1,_,h.1.2,h.2,e⟩

theorem bounded (ℓ : ℝ) : second N Q f s ℓ ≤ peak N Q f s := by
  apply csSup_le (insert_nonempty ..)
  rintro _ (rfl|⟨z,h,rfl⟩)
  · exact (H.hpos H.first_mem).le
  · exact (min_le_left ..).trans (H.maximum h.1.1)

end Trace
end Passages
end
end CoulombR12
