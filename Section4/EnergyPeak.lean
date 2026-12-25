import CoulombR3.Section4.EnergyMajorant
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}

open ProbabilityTheory TreeVolume
variable [NeZero n]

def region (B : ExtendedBackground) (n : ℕ) := {x : State n | x ∈ safe 0 ∧ inside B x}

lemma region_meas (B : ExtendedBackground) (n : ℕ) : MeasurableSet (region B n) := by
  change MeasurableSet (Particles.safe 0 ∩ {x : State n | inside B x})
  refine (open_safe (n:=n) 0).measurableSet.inter ?_
  unfold inside
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun ((B.hf_meas 0).comp (measurable_pi_apply i))
      (measurable_const (a:=(0:ℝ)))).compl

lemma in_region (B : ExtendedBackground) (n : ℕ) :
    ∀ᵐ x ∂samples B (Fin n), x ∈ region B n := (safe_ae B n).and (inside_ae B n)

lemma pot_c (h : x ∈ safe 0) : ContinuousAt pot x := by
  have c (i j : Fin n) : ContinuousAt (fun y : State n => pe (y i) (y j)) x := by
    by_cases e : i = j
    · subst j
      simp only [pe,sub_self,norm_zero,inv_zero]
      exact continuousAt_const
    exact (((continuous_apply i).fst.sub (continuous_apply j).fst).norm.continuousAt).inv₀
      (h i j e).ne'
  unfold pot
  unfold ContinuousAt
  refine (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => c i j)).div_const _

lemma fixed_on {s : Set (State n)} (np : 0 < (n:ℝ))
    (hs : ∀ x ∈ s, x ∈ safe 0) (ht : 0 ≤ t) :
    Continuous fun x : s => run x.val t := by
  rw [continuous_iff_continuousAt]
  exact fun x => (smooth_fixed ht np (hs x.val x.property) (right_mem_Icc.mpr ht)).1.continuousAt.comp
    continuous_subtypeVal.continuousAt

lemma combined_cont (B : ExtendedBackground) (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 B.T) :
    Continuous fun x : region B n => combinedError B x.val t := by
  have m := B.hf_prob t ht
  have f := fixed_on (s:=region B n) np (fun _ h => h.1) ht.1
  have p : Continuous (fun x : region B n => pot (run x.val t)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (pot_c (safe_run np x.property.1 ht.1)).comp_of_eq f.continuousAt rfl
  have v : Continuous (fun x : region B n => observed B x.val t ^ 2) := by
    exact ((assign_cont (n:=n) (supports ht)).comp f).congr fun x =>
      (empirical_eq (inj_safe (safe_run np x.property.1 ht.1)) _).symm
  exact v.add ((((kin_c n).comp f).sub continuous_const).abs.add (p.sub continuous_const).abs)

lemma combined_bdd (G : Background.Solution a T) (np : 0 < (n:ℝ))
    (h : x ∈ region G.extended n) : BddAbove (combinedError G.extended x '' Icc 0 T) := by
  refine ⟨coeff G.extended * initial x,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact combined_cap G np h.1 h.2 ht

theorem peak_meas (G : Background.Solution a T) (n : ℕ) [NeZero n] :
    AEMeasurable (peak G.extended) (samples G.extended (Fin n)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [←Measure.restrict_eq_self_of_ae_mem (in_region G.extended n)]
  apply aemeasurable_restrict_of_measurable_subtype (region_meas _ _)
  exact sup_meas (F:=fun x : region G.extended n => combinedError G.extended x.val)
    (T:=G.extended.T) (fun t ht => combined_cont _ np ht)
    (fun x => combined_bdd G np x.property)

theorem peak_cap (G : Background.Solution a T) (n : ℕ) [NeZero n] :
    ∀ᵐ x ∂samples G.extended (Fin n),
      0 ≤ peak G.extended x ∧ peak G.extended x ≤ coeff G.extended * initial x := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  filter_upwards [in_region G.extended n] with x hx
  exact ⟨(combined_nn G.extended x 0).trans
    (le_csSup (combined_bdd G np hx) ⟨0,G.origin,rfl⟩),
    sup_le G.origin.2 (fun _ ht => combined_cap G np hx.1 hx.2 ht)⟩

end
end CoulombR3.Section4.Energy
