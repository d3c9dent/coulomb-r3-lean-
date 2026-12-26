import CoulombR3.Section4.MatchingGrid
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Matching
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Type} [Fintype I] {A : X → I} {D' : Y → I}
    {q : Measure (X × Y)}


variable {J : ℕ → Type} [∀ i, Fintype (J i)] {F : X → Y → ℝ}

namespace Grid
variable (G : Grid X Y J)

lemma build [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (mf : Measurable (uncurry F)) (nn : ∀ x y, 0 ≤ F x y) (a : G.Valid F μ ν)
    (r : gap (G.left 0) (G.right 0) μ ν = 0) (m : ℕ) :
    ∃ q, Plan μ ν q ∧ Integrable (uncurry F) q ∧
      (∫ z, F z.1 z.2 ∂q) ≤ G.bill m μ ν + G.price m * μ.real univ := by
  induction m generalizing μ ν with
  | zero =>
    rw [bill,Finset.range_zero,Finset.sum_empty,zero_add]
    exact ⟨_,root_plan (G.ml 0) (G.mr 0) r,G.layer_cost mf nn a 0⟩
  | succ m ih =>
    let A := G.left (m+1)
    let D := G.right (m+1)
    let M := rest A D μ ν
    let N := rest D A ν μ
    have l : Partition A := G.ml _
    have d : Partition D := G.mr _
    have v : G.Valid F M N := fun i q ql qr => a i q
      (ql.trans (rest_le A D μ ν)) (qr.trans (rest_le D A ν μ))
    have same (j : ℕ) (h : j ≤ m+1) :
        gap (G.left j) (G.right j) M N = gap (G.left j) (G.right j) μ ν :=
      gap_rest l d (G.ml j) (G.mr j) (G.refines h)
    obtain ⟨p,hp,ip,bp⟩ := ih v ((same 0 (Nat.zero_le _)).trans r)
    have e : G.bill m M N = G.bill m μ ν :=
      Finset.sum_congr rfl fun i hi => congrArg (G.price i * ·)
        (same (i+1) (Nat.succ_le_succ (Finset.mem_range.mp hi).le))
    rw [e] at bp
    let q := layer A D μ ν
    have hq := layer_plan A D μ ν
    obtain ⟨iq,bq⟩ := G.layer_cost mf nn a (m+1)
    refine ⟨p+q,⟨?_,?_⟩,ip.add_measure iq,?_⟩
    · rw [Measure.map_add _ _ measurable_fst,hp.left,hq.left]
      exact reassemble l D μ ν
    · rw [Measure.map_add _ _ measurable_snd,hp.right,hq.right]
      exact reassemble d A ν μ
    apply (integral_add_measure ip iq).le.trans
    apply (add_le_add bp bq).trans
    rw [bill, bill,Finset.sum_range_succ]
    exact add_le_add_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (left_mass l d) (G.nn m)) _) _

theorem partition_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (mf : Measurable (uncurry F)) (nn : ∀ x y, 0 ≤ F x y) (a : G.Valid F μ ν)
    (r : gap (G.left 0) (G.right 0) μ ν = 0) (m : ℕ) :
    infCost F μ ν ≤ G.bill m μ ν + G.price m := by
  obtain ⟨_,p,i,b⟩ := G.build mf nn a r m
  rw [probReal_univ,mul_one] at b
  exact (p.apply nn i).trans b

end Grid

end
end CoulombR3.Section4.Matching
