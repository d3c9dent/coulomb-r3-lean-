import CoulombR12.Exceptional.Continuity

/-! Compact projections and upper semicontinuity of section volume.
We use outer regularity in the velocity space only. -/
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

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {E : Set (X × Y)} {F : Set Y}

lemma project (k : IsCompact F) (m : IsClosed E) :
    IsClosed {x | ∃ y ∈ F, (x,y) ∈ E} := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp k
  let f (z : X × F) := (z.1,(z.2.val : Y))
  have h : Continuous f := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have e : {x | ∃ y ∈ F, (x,y) ∈ E} = Prod.fst '' (f ⁻¹' E) := by
    ext x
    exact ⟨fun ⟨y,hy,h⟩ => ⟨(x,⟨y,hy⟩),h,rfl⟩,
      fun ⟨⟨x',y⟩,i,j⟩ => by dsimp at j; subst x; exact ⟨y,y.property,i⟩⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (m.preimage h)

lemma closed_section [MeasurableSpace Y] (ν : Measure Y) [ν.OuterRegular]
    [IsFiniteMeasure ν] (k : IsCompact F) (m : IsClosed E) (s : ∀ z ∈ E, z.2 ∈ F) (A : ℝ) :
    IsClosed {x | A ≤ ν.real (Prod.mk x ⁻¹' E)} := by
  rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have a : ν.real (Prod.mk x ⁻¹' E) < A := lt_of_not_ge hx
  have b : ν (Prod.mk x ⁻¹' E) < ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Prod.mk x ⁻¹' E))] 
    exact (ENNReal.ofReal_lt_ofReal_iff (measureReal_nonneg.trans_lt a)).mpr a
  obtain ⟨U,u,o,h⟩ := (Prod.mk x ⁻¹' E).exists_isOpen_lt_of_lt _ b
  have v := project (k.inter_right o.isClosed_compl) m
  refine mem_of_superset (v.isOpen_compl.mem_nhds (x:=x) ?_) ?_
  · rintro ⟨y,⟨_,z⟩,e⟩
    exact z (u e)
  intro w hw
  have q : Prod.mk w ⁻¹' E ⊆ U := by
    intro y hy
    by_contra n
    exact hw ⟨y,⟨s (w,y) hy,n⟩,hy⟩
  have ap : 0 < A := measureReal_nonneg.trans_lt a
  have t := ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top |>.mpr h
  rw [ENNReal.toReal_ofReal ap.le] at t
  exact not_le_of_gt ((measureReal_mono q).trans_lt t)

lemma for_all {ι : Sort*} {f : X → ι → Prop}
    (c : ∀ i, IsClosed {x | f x i}) : IsClosed {x | ∀ i, f x i} := by
  rw [ofPred_forall]
  exact isClosed_iInter c
end

abbrev Curve := C(ℝ,R3)
def Lips (D : ℝ) (f : ℝ → R3) := ∀ t s, dist (f t) (f s) ≤ D * dist t s
def curves (D : ℝ) : Set Curve := {Z | (∀ t, ‖Z t‖ ≤ D) ∧ Lips D Z}

lemma Lips.cont (dn : 0 ≤ D) (h : Lips D Z) : Continuous Z :=
  (show LipschitzWith ⟨D,dn⟩ Z from LipschitzWith.of_dist_le_mul h).continuous

lemma curves_trace (dn : 0 ≤ D) {Y : Curve} (h : Y ∈ curves D) : Trace T D Y :=
  ⟨dn,Y.continuous,fun {t s} _ _ => by simpa only [Real.dist_eq] using h.2 t s⟩

theorem curves_compact (dn : 0 ≤ D) : IsCompact (curves D) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have e : ContinuousMap.toFun '' curves D =
        {Z : ℝ → R3 | (∀ t, Z t ∈ closedBall (0:R3) D)} ∩ {Z | Lips D Z} := by
      ext Z
      constructor
      · rintro ⟨f,⟨b,c⟩,rfl⟩
        exact ⟨fun t => mem_closedBall_zero_iff.mpr (b t),c⟩
      rintro ⟨b,c⟩
      exact ⟨⟨Z,c.cont dn⟩,⟨fun t => mem_closedBall_zero_iff.mp (b t),c⟩,rfl⟩
    rw [e]
    refine (isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)).inter_right ?_
    exact for_all fun t => for_all fun s =>
      isClosed_le ((continuous_apply t).dist (continuous_apply s)) continuous_const
  intro t
  apply Metric.equicontinuousAt_iff.mpr
  intro ε ep
  refine ⟨ε/(D+1),by positivity,?_⟩
  intro s h f
  have l := (lt_div_iff₀ (by positivity : 0 < D+1)).mp h
  refine (f.property.2 t s).trans_lt ?_
  rw [dist_comm]
  linarith [dist_nonneg (x:=s) (y:=t)]

end Exceptional
end
end CoulombR12
