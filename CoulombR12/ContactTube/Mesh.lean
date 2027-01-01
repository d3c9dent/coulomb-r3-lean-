import CoulombR12.BlockVolume.Grid
import CoulombR12.Detail.Separation
import CoulombR12.Convergence.Chapter

/-! Tube counting at the length scale of a prescribed curve, as used in the introduction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ContactTube
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
open BlockVolume (Index date select)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Γ : ℝ → R3}
    {Y : ℝ → Ω → R3} {a T b C c M L R s t : ℝ} {F : FlowData a T}

/-- Pick one actual time in every nonempty bin of the length parameter.
The parameter need not be strictly increasing. -/
lemma sample {f : ℝ → ℝ} (tp : 0 ≤ T) (bp : 0 < b)
    (h : MapsTo f (Icc 0 T) (Icc 0 L)) :
    ∃ u : Index L b → ℝ, (∀ i, u i ∈ Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∃ i, |f t - f (u i)| ≤ b := by
  let A (i : Index L b) := {s | s ∈ Icc 0 T ∧ f s ∈ Icc (date L b i) (date L b i+b)}
  have q (i : Index L b) : ∃ s ∈ Icc 0 T, (A i).Nonempty → s ∈ A i := by
    by_cases e : (A i).Nonempty
    · obtain ⟨s,m⟩ := e
      exact ⟨s,m.1,fun _ => m⟩
    exact ⟨0,⟨le_rfl,tp⟩,fun a => (e a).elim⟩
  choose u j k using q
  refine ⟨u,j,?_⟩
  intro t ht
  obtain ⟨i,l,d⟩ := select (h ht) bp
  have v : t ∈ A i := ⟨ht,l,by linarith [(abs_le.mp d).1]⟩
  obtain ⟨a,c⟩ := (k i ⟨_,v⟩).2
  exact ⟨i,abs_le.mpr ⟨by linarith,by linarith [v.2.2]⟩⟩

/-- Counting tubes on a deterministic family of levels. The conclusion
bounds outer measure, so that no measurability of the hit time is needed. -/
theorem sweep {f : ℝ → ℝ} {E : Set Ω} (tp : 0 ≤ T) (bp : 0 < b) (cp : 0 ≤ C)
    (h : MapsTo f (Icc 0 T) (Icc 0 L))
    (step : ∀ x ∈ E, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖Y t x - Y s x‖ ≤ |f t-f s|)
    (hit : ∀ x ∈ E, ∃ t ∈ Icc 0 T, ‖Y t x‖ ≤ b)
    (law : ∀ s ∈ Icc 0 T, μ {x | ‖Y s x‖ ≤ 2*b} ≤ ENNReal.ofReal (C*(2*b)^3)) :
    μ E ≤ ENNReal.ofReal (8*C*(b^3+b^2*L)) := by
  obtain ⟨u,j,k⟩ := sample tp bp h
  have sub : E ⊆ ⋃ i, {x | ‖Y (u i) x‖ ≤ 2*b} := by
    intro x hx
    obtain ⟨t,l,d⟩ := hit x hx
    obtain ⟨i,p⟩ := k t l
    have q := (step x hx (u i) (j i) t l).trans p
    rw [norm_sub_rev] at q
    exact mem_iUnion.mpr ⟨i,(norm_le_norm_sub_add (Y (u i) x) (Y t x)).trans (by linarith)⟩
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le μ _).trans ?_)
  apply (Finset.sum_le_sum (fun i _ => law (u i) (j i))).trans
  have ln := (h (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,tp⟩)).1.trans
    (h (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,tp⟩)).2
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show Fintype.card (Index L b) = ⌊L/b⌋₊+1 from Fintype.card_fin _,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  exact (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le (div_nonneg ln bp.le)) 1)
    (by positivity : 0 ≤ C*(2*b)^3)).trans_eq (by field_simp;ring)

end
end CoulombR12.ContactTube
