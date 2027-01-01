import CoulombR12.Passages.Peaks

/-! A fixed common cover independent of all the stopped trajectories.
Cells are closed and may overlap at endpoints. -/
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

def count (T ℓ : ℝ) := ⌈T/ℓ⌉₊+2
def block (ℓ : ℝ) (k : ℕ) := Icc ((k:ℝ)*ℓ) ((k+1:ℝ)*ℓ)

lemma width (a : s ∈ block ℓ k) (b : t ∈ block ℓ k) : |t-s| ≤ ℓ :=
  abs_le.mpr ⟨by linarith [a.1,a.2,b.1,b.2],by linarith [a.1,a.2,b.1,b.2]⟩

lemma cover (st : s ≤ T) (lp : 0 < ℓ) (e : t ∈ Icc 0 s) :
    ∃ k ∈ Finset.range (count T ℓ), t ∈ block ℓ k := by
  refine ⟨⌊t/ℓ⌋₊, Finset.mem_range.mpr ?_, (le_div_iff₀ lp).mp
    (Nat.floor_le (div_nonneg e.1 lp.le)), ((div_lt_iff₀ lp).mp (Nat.lt_floor_add_one _)).le⟩
  have b := (Nat.floor_le (div_nonneg e.1 lp.le)).trans
    ((div_le_div_of_nonneg_right (e.2.trans st) lp.le).trans (Nat.le_ceil _))
  have a : ⌊t/ℓ⌋₊ ≤ ⌈T/ℓ⌉₊ := by exact_mod_cast b
  unfold count
  omega

theorem sum_over_cells (st : s ≤ T) (lp : 0 < ℓ)
    (me : MeasurableSet E) (sub : E ⊆ Icc 0 s)
    (fi : IntegrableOn f E) (fn : ∀ t ∈ E, 0 ≤ f t)
    (local_bound : ∀ k : ℕ, (∫ t in E ∩ block ℓ k, f t) ≤ C) :
    (∫ t in E, f t) ≤ (count T ℓ : ℝ) * C := by
  let F := Finset.range (count T ℓ)
  let g (i : ℕ) := (E ∩ block ℓ i).indicator f
  have m (i) : MeasurableSet (E ∩ block ℓ i) := me.inter measurableSet_Icc
  have j (i) : Integrable (g i) volume :=
    (integrable_indicator_iff (m i)).mpr (fi.mono_set inter_subset_left)
  rw [← integral_indicator me]
  calc
    _ ≤ ∫ t, ∑ i ∈ F, g i t := by
      apply integral_mono (integrable_indicator_iff me |>.mpr fi)
        (integrable_finsetSum F (fun i _ => j i))
      intro t
      have a (i : ℕ) (_ : i ∈ F) : 0 ≤ g i t :=
        indicator_nonneg (s := E ∩ block ℓ i) (fun u z => fn u z.1) t
      by_cases h : t ∈ E
      · obtain ⟨i,hi,b⟩ := cover st lp (sub h)
        have l := Finset.single_le_sum a (show i ∈ F from hi)
        rw [indicator_of_mem h]
        exact le_trans (le_of_eq (indicator_of_mem (s := E ∩ block ℓ i) ⟨h,b⟩ f).symm) l
      · rw [indicator_of_notMem h]
        exact Finset.sum_nonneg a
    _ = ∑ i ∈ F, ∫ t in E ∩ block ℓ i, f t := by
      rw [integral_finsetSum F (fun i _ => j i)]
      exact Finset.sum_congr rfl (fun i _ => integral_indicator (m i))
    _ ≤ ∑ _i ∈ F, C := Finset.sum_le_sum (fun i _ => local_bound i)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]

/-- The two sides of the radial estimate are kept separate. The lower
one only applies on short intervals and relative to a local minimum. -/
def Lower (Q c : ℝ) (f : ℝ → ℝ) (s ℓ : ℝ) :=
  ∀ u ∈ Icc 0 s, ∀ t ∈ Icc 0 s, |t-u| ≤ ℓ → f u ≤ f t →
    c * (f u + Q * |t-u|) ≤ f t

theorem on_cell (H : Trace N Q f s) (low : Lower Q c f s ℓ) (cu : c ≤ 1) (cp : 0 < c)
    (sub : E ⊆ Icc 0 s) (cut : ∀ t ∈ E, p ≤ f t) (k : ℕ) :
    ∃ τ ∈ Icc 0 s, ∀ t ∈ E ∩ block ℓ k, c/2 * (p+Q*|t-τ|) ≤ f t := by
  let I := Icc 0 s ∩ block ℓ k
  have b : E ∩ block ℓ k ⊆ I := fun _ h => ⟨sub h.1,h.2⟩
  rcases I.eq_empty_or_nonempty with a|a
  · exact ⟨0,left_mem_Icc.mpr H.time,fun _ h => ((Set.notMem_empty _) (a ▸ b h)).elim⟩
  have cmp : IsCompact I := isCompact_Icc.inter_right isClosed_Icc
  obtain ⟨τ,m,e⟩ := cmp.exists_isMinOn a (H.cont.mono inter_subset_left)
  refine ⟨τ,m.1,fun t ht => ?_⟩
  have h := low τ m.1 t (sub ht.1) (width m.2 ht.2) (e (b ht))
  have j : c*p ≤ f t :=
    (mul_le_mul_of_nonneg_left (cut t ht.1) cp.le).trans (mul_le_of_le_one_left (H.pos t (sub ht.1)).le cu)
  linarith only [h,j,mul_nonneg cp.le (H.pos τ m.1).le]

end Passages
end
end CoulombR12
