import CoulombR3.Section4.EnergyEdges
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
variable {e f : Edge n}


def same (i j : Fin n) : ℝ := if j = i then 1 else 0
def shared (e f : Edge n) : ℝ :=
  same e.1 f.1 + same e.2 f.1 + (same e.1 f.2 + same e.2 f.2)

lemma cov_le (B : ExtendedBackground) (e f : Edge n) :
    covariance (link e) (link f) (samples B (Fin n)) ≤ shared e f * momentCap B 2 := by
  have b := (cap_one B 2)
  by_cases h : e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
  · obtain ⟨a,c,d,l⟩ := h
    have ind : IndepFun (link e) (link f) (samples B (Fin n)) := by
      have v := (trial B n).hZ_iIndep
      exact (v.indepFun_prodMk_prodMk (trial B n).hZ_meas e.1 e.2 f.1 f.2 a c d l).comp
        pe_meas pe_meas
    rw [ind.covariance_eq_zero (link_l2 B e).1 (link_l2 B f).1]
    simp [shared,same,a.symm,c.symm,d.symm,l.symm]
  have s : 1 ≤ shared e f := by
    unfold shared same
    split_ifs <;> norm_num
    grind
  obtain ⟨a,va⟩ := link_l2 B e
  obtain ⟨c,vc⟩ := link_l2 B f
  have w := variance_nonneg (link e-link f) (samples B (Fin n))
  rw [variance_sub a c] at w
  apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans b) s)
  linarith

lemma shared_sum (e : Edge n) : (∑ f : Edge n, shared e f) = 4*(n:ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [shared,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  simp [same]
  ring

lemma variance_links (B : ExtendedBackground) (n : ℕ) :
    variance (∑ e : Edge n, link e) (samples B (Fin n)) ≤
      4*(n:ℝ)^3*momentCap B 2 := by
  rw [variance_sum (fun i => (link_l2 B i).1)]
  apply (Finset.sum_le_sum (fun e _ => Finset.sum_le_sum fun f _ => cov_le B e f)).trans_eq
  simp_rw [←Finset.sum_mul,shared_sum]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end
end CoulombR3.Section4.Energy
