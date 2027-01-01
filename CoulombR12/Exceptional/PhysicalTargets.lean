import CoulombR12.Exceptional.GroupTarget
import CoulombR12.Exceptional.Weighted

/-! ATG test groups, ideal changes of velocity, and uniformity of the
exceptional set over all such targets. -/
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

variable {N Q G : ℝ} {S : GroupSystem k} {i j : Fin k}


theorem representatives (P : Density T) (k₀ : ℕ)
    (hl : 0 ≤ L) (hg : 0 ≤ G) (R C : ℝ) :
    ∃ (D : ℝ) (m : ℕ), 0 < D ∧ ∀ k ≤ k₀, ∀ S : TestGroup k,
      S.L₀ = L → S.G = G → S.C₀ = R → S.Emax = C → S.t₁ ≤ T →
      (∀ i, ∀ t ∈ S.J, S.F i t = selfField P.f t (S.x i t)) →
      ∀ i, ∀ p : ℝ, S.N ^ (-(0.499:ℝ)) ≤ p →
      ∃ Z ∈ good P D p m, EqOn Z (S.x i) S.J := by
  obtain ⟨D,m,d,h⟩ := uniform_groups P k₀ (TestGroup.gmConst k₀ G R C) hl hg
  refine ⟨D,m,d,?_⟩
  intro k hk S l g r c st f i p hp
  subst G R C
  have b := (S.apriori_bounds hk).1
  have w : Group P S.toGroupSystem S.G :=
    ⟨by linarith [S.hN3],Icc_subset_Icc S.ht₀.ge st,S.len_le_one,
      S.hg_bound,f,fun j t _ => S.hB_zero j t⟩
  refine h _ hk _ l w i ?_ p hp
  intro t ht
  change ‖(S.x i t,S.v i t)‖ ≤ _
  rw [Prod.norm_def]
  exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans (b i t ht)

lemma free_curve (P : Density T) (hs : s ∈ Icc 0 T) (hz : ‖z‖ ≤ L)
    (d : domainSize P L ≤ D) (dp : domainSize P (domainSize P L) ≤ D)
    (dn : 0 ≤ D) (pn : 0 ≤ p) :
    ∃ Z ∈ good P D p 1, EqOn Z (free P s z) (Icc 0 T) := by
  have tn := hs.1.trans hs.2
  obtain ⟨Z,h,e⟩ := continuous_trace tn (flight_part P hs hz (Subset.rfl : Icc 0 T ⊆ Icc 0 T))
  have u : Z ∈ curves D := ⟨fun t => (h.1 t).trans d,fun t a =>
    (h.2 t a).trans (mul_le_mul_of_nonneg_right d dist_nonneg)⟩
  refine ⟨Z,join P u (A:=0) le_rfl dp (by rw [zero_mul]; positivity)
    (ι:=Fin 1) (by simp) (fun _ => 0) (fun _ => T) (fun _ => ⟨le_rfl,tn,le_rfl⟩)
    ?_ (fun _ => agrees_free hs hz le_rfl Subset.rfl tn e),e⟩
  simp only [iUnion_const, times,measureReal_restrict_apply measurableSet_Icc.compl,
    compl_inter_self,measureReal_empty]
  positivity

theorem jump (P : Density T) (hs : s ∈ Icc 0 T) {z w : PhasePoint} (h : z.1 = w.1)
    (hz : ‖z‖ ≤ L) (hw : ‖w‖ ≤ L)
    (d : domainSize P L ≤ D) (dp : domainSize P (domainSize P L) ≤ D)
    (dn : 0 ≤ D) (pn : 0 ≤ p) :
    ∃ Z ∈ good P D p 2, EqOn Z (free P s z) (Icc 0 s) ∧ EqOn Z (free P s w) (Icc s T) := by
  have tn := hs.1.trans hs.2
  obtain ⟨F,y,l,r⟩ := bind (flight_part P hs hz (Icc_subset_Icc le_rfl hs.2))
    hs.1 hs.2 (flight_part P hs hw (Icc_subset_Icc hs.1 le_rfl))
    (by simp only [free,P.move_self hs,h])
  obtain ⟨Z,g,e⟩ := continuous_trace tn y
  have h₁ := (e.mono (Icc_subset_Icc le_rfl hs.2)).trans l
  have h₂ := (e.mono (Icc_subset_Icc hs.1 le_rfl)).trans r
  have u : Z ∈ curves D := ⟨fun t => (g.1 t).trans d,fun t a =>
    (g.2 t a).trans (mul_le_mul_of_nonneg_right d dist_nonneg)⟩
  let a (i : Bool) := if i then s else 0
  let b (i : Bool) := if i then T else s
  refine ⟨Z,join P u (A:=0) le_rfl dp (by rw [zero_mul]; positivity)
    (ι:=Bool) (by simp) a b ?_ ?_ ?_,h₁,h₂⟩
  · rintro (_|_)
    · exact ⟨le_rfl,hs.1,hs.2⟩
    · exact ⟨hs.1,hs.2,le_rfl⟩
  · rw [times,measureReal_restrict_apply (MeasurableSet.iUnion fun _ => measurableSet_Icc).compl]
    have empty : (⋃ i, Icc (a i) (b i))ᶜ ∩ Icc 0 T = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨f,k⟩
      apply f
      rcases le_total t s with v|v
      · exact mem_iUnion.mpr ⟨false,k.1,v⟩
      · exact mem_iUnion.mpr ⟨true,v,k.2⟩
    rw [empty,measureReal_empty]
    positivity
  · rintro (_|_)
    · exact agrees_free hs hz le_rfl (Icc_subset_Icc le_rfl hs.2) hs.1 h₁
    · exact agrees_free hs hw le_rfl (Icc_subset_Icc hs.1 le_rfl) hs.2 h₂

end Application

end Exceptional
end
end CoulombR12
