import CoulombR12.RankTest.Cut

/-! Uniform time dependence of the field gradient and a two-density estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Directional
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {g k : ℝ → PhasePoint → X}

/-- Forward stability of the spatial convolution in the uniform norm.
No derivatives of the singular kernel are taken. -/
theorem delta (h : CompactJet R C T g) (l : CompactJet R M S k)
    (A : R3 →L[ℝ] X →L[ℝ] Y) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 S)
    (e : 0 ≤ ε) (b : ∀ z, ‖g t z - k s z‖ ≤ ε) (x : R3) :
    ‖convK A g t x - convK A k s x‖ ≤ Jet.cap A ε R := by
  let G (_ : ℝ) (z : PhasePoint) := g t z - k s z
  have u : CompactJet R ε T G := by
    refine ⟨e,?_,fun _ _ => b,?_⟩
    · exact (((h.slice ht).sub (l.slice hs)).comp continuous_snd).continuousOn
    intro _ _ z hz
    by_contra! hn
    have hg : g t z = 0 := by_contra fun i => hn.not_ge (h.supp _ ht _ i)
    have hk : k s z = 0 := by_contra fun i => hn.not_ge (l.supp _ hs _ i)
    exact hz (by simp [G,hg,hk])
  have i := Jet.convolution_bound u A ht x
  unfold convK at i ⊢
  rw [← integral_sub (h.int A ht x) (l.int A hs x)]
  simpa only [term,G,map_sub] using i

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] in
theorem jet_uniform (h : CompactJet R C T g) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist s t < δ →
      ∀ z : PhasePoint, ‖g s z-g t z‖ ≤ ε := by
  have k : IsCompact (Icc (0:ℝ) T ×ˢ closedBall (0:PhasePoint) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have c := k.uniformContinuousOn_of_continuous (h.cont.mono (prod_mono_right (subset_univ _)))
  obtain ⟨δ,b,m⟩ := Metric.uniformContinuousOn_iff.mp c _ e
  refine ⟨δ,b,?_⟩
  intro s hs t ht u z
  by_cases l : ‖z‖ ≤ R
  · have j := mem_closedBall_zero_iff.mpr l
    rw [← dist_eq_norm]
    exact (m (s,z) ⟨hs,j⟩ (t,z) ⟨ht,j⟩ (by simpa [Prod.dist_eq] using u)).le
  have a : g s z = 0 := by_contra fun i => l (h.supp _ hs _ i)
  have d : g t z = 0 := by_contra fun i => l (h.supp _ ht _ i)
  simpa [a,d] using e.le

theorem conv_uniform (h : CompactJet R C T g) (A : R3 →L[ℝ] X →L[ℝ] Y) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist s t < δ →
      ∀ x : R3, ‖convK A g s x - convK A g t x‖ ≤ ε := by
  let D := 1+|‖A‖*mass R|
  have j : 0 < D := by unfold D; positivity
  obtain ⟨δ,b,m⟩ := jet_uniform h (div_pos e j)
  refine ⟨δ,b,?_⟩
  intro s hs t ht u x
  apply (delta h h A hs ht (div_pos e j).le (m s hs t ht u) x).trans
  have l : ‖A‖*mass R ≤ D := by unfold D; linarith [le_abs_self (‖A‖*mass R)]
  unfold Jet.cap
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right l (div_pos e j).le).trans_eq (mul_div_cancel₀ _ j.ne')

end
end CoulombR12.Directional
