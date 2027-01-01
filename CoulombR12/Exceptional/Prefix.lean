import CoulombR12.Exceptional.Prolong

/-! Two extra unforced pieces suffice to include a bounded path on
any closed subinterval in the full-time family. -/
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


lemma agrees_free (hs : s ∈ Icc 0 T) (hz : ‖z‖ ≤ L) (ha : 0 ≤ A)
    (sub : Icc a b ⊆ Icc 0 T) (ab : a ≤ b)
    (e : EqOn Z (free P s z) (Icc a b)) :
    agrees P Z (domainSize P L) A a b := by
  refine ⟨fun t => P.move s t z,
    ⟨(P.curve_cont s z).continuousOn,fun t ht u hu => P.pos_step hs (sub ht) (sub hu) z,?_⟩,
    fun _ h => e h,move_bound P hs (sub (left_mem_Icc.mpr ab)) hz⟩
  intro t ht u hu
  simpa only [accel,P.vel_step hs (sub ht) (sub hu) z,sub_self,norm_zero] using ha

def plus (a b : ℝ) (u : Fin m → ℝ) : Option (Option (Fin m)) → ℝ
  | none => a
  | some none => b
  | some (some i) => u i

theorem prefix_join (P : Density T) (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ T)
    (f : ℝ → R3) (h : boundedOn f a b L) (dn : domainSize P L ≤ D)
    (d : domainSize P (domainSize P L) ≤ D)
    (hn : m ≤ n) (u v : Fin m → ℝ)
    (dates : ∀ i, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b)
    (rest : (times T).real (Icc a b \ ⋃ i, Icc (u i) (v i)) ≤ D*p^(0.45:ℝ))
    (an : 0 ≤ A) (room : A*growth P ≤ D*p^(0.45:ℝ))
    (ss : ∀ Z : Curve, EqOn Z f (Icc a b) → ∀ i, agrees P Z L A (u i) (v i)) :
    ∃ Z ∈ good P D p (n+2), EqOn Z f (Icc a b) := by
  obtain ⟨Z,g,e,left,right⟩ := prolong P ha ab hb f h
  have hd : Z ∈ curves D :=
    ⟨fun t => (g.1 t).trans dn,fun t s => (g.2 t s).trans (mul_le_mul_of_nonneg_right dn dist_nonneg)⟩
  have ln := (norm_nonneg _).trans (h.1 _ (left_mem_Icc.mpr ab))
  have up := bigger P (ha.trans (ab.trans hb)) ln
  refine ⟨Z,join P hd an d room (ι:=Option (Option (Fin m)))
    (by simp only [Fintype.card_option,Fintype.card_fin]; omega)
    (plus 0 b u) (plus a T v) ?_ ?_ ?_,e⟩
  · rintro (_|(_|i))
    · exact ⟨le_rfl,ha,ab.trans hb⟩
    · exact ⟨ha.trans ab,hb,le_rfl⟩
    exact ⟨ha.trans (dates i).1,(dates i).2.1,(dates i).2.2.trans hb⟩
  · let I := (⋃ i, Icc (plus 0 b u i) (plus a T v i))ᶜ
    have im : MeasurableSet I := (MeasurableSet.iUnion fun _ => measurableSet_Icc).compl
    have ih : (times T).real I = (times T).real (I ∩ Icc 0 T) := by
      rw [times,measureReal_restrict_apply im,
        measureReal_restrict_apply (im.inter measurableSet_Icc),inter_assoc,inter_self]
    rw [ih]
    apply le_trans _ rest
    refine measureReal_mono ?_
    rintro x ⟨hx,j⟩
    have l : x ∉ Icc 0 a := fun y => hx (mem_iUnion.mpr ⟨none,y⟩)
    have r : x ∉ Icc b T := fun y => hx (mem_iUnion.mpr ⟨some none,y⟩)
    refine ⟨⟨le_of_not_ge (fun q => l ⟨j.1,q⟩),le_of_not_ge (fun q => r ⟨q,j.2⟩)⟩,?_⟩
    intro y
    obtain ⟨i,w⟩ := mem_iUnion.mp y
    exact hx (mem_iUnion.mpr ⟨some (some i),w⟩)
  · rintro (_|(_|i))
    · exact agrees_free ⟨ha,ab.trans hb⟩
        (by simpa [Prod.norm_def] using h.1 a (left_mem_Icc.mpr ab) : ‖((f a,0):PhasePoint)‖ ≤ L)
        an (Icc_subset_Icc le_rfl (ab.trans hb)) ha left
    · exact agrees_free ⟨ha.trans ab,hb⟩
        (by simpa [Prod.norm_def] using h.1 b (right_mem_Icc.mpr ab) : ‖((f b,0):PhasePoint)‖ ≤ L)
        an (Icc_subset_Icc (ha.trans ab) le_rfl) hb right
    obtain ⟨Y,hc,x,y⟩ := ss Z e i
    exact ⟨Y,hc,x,y.trans up⟩

end Application

end Exceptional
end
end CoulombR12
