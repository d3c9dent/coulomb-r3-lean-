import CoulombR12.Exceptional.Occupied

/-! One step of the force tail estimate. Increasing the radius by four
halves the corresponding speed. The enlarged shell has total impulse
at most eight times the occupation constant times the old speed. -/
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


def cutForce (N p r : ℝ) := 1 / (N * (max p r)^2)

lemma int_cut (S : GroupSystem k) (i j : Fin k) (hp : 0 < p) :
    IntegrableOn (fun t => cutForce S.N p (S.r i j t)) S.J := by
  have cr : ContinuousOn (S.r i j) S.J := ((S.hx_cont i).sub (S.hx_cont j)).norm
  have nn := S.hN
  have cm : ContinuousOn (fun t => max p (S.r i j t)) S.J := continuousOn_const.sup cr
  have h : ContinuousOn (fun t => cutForce S.N p (S.r i j t)) S.J :=
    continuousOn_const.div (continuousOn_const.mul (cm.pow 2))
      (fun t _ => ne_of_gt (mul_pos nn (pow_pos (hp.trans_le (le_max_left p (S.r i j t))) 2)))
  exact h.integrableOn_Icc

lemma cut_maximum (np : 0 < N) (pp : 0 < p) (e : N*Q^2*p=1) (x : ℝ) :
    cutForce N p x ≤ Q^2/p := by
  have h : 0 < max p x := pp.trans_le (le_max_left ..)
  unfold cutForce
  refine le_trans (b:=1/(N*p^2)) (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left ..)) ?_
  rw [div_le_div_iff₀ (by positivity) pp]
  exact le_of_eq (by linear_combination -p*e)

lemma restricted_cover (a b : ℝ) (h : CoveredByIntervals I n r) (rn : 0 ≤ r) :
    ∃ J : Set ℝ, MeasurableSet J ∧ I ⊆ J ∧
      (volume.restrict (Icc a b)).real J ≤ n*r := by
  obtain ⟨m,F,mn,f,g⟩ := h
  refine ⟨_,MeasurableSet.iUnion (fun i => measurableSet_Icc (a:=(F i).1) (b:=(F i).2)),g,?_⟩
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have t (i : Fin m) : (volume.restrict (Icc a b)).real (Icc (F i).1 (F i).2) ≤ r := by
    rw [measureReal_restrict_apply measurableSet_Icc]
    refine (measureReal_mono inter_subset_left isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Real.volume_real_Icc]
    exact max_le (f i).2 rn
  refine (Finset.sum_le_sum (fun i _ => t i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  gcongr

theorem scale_step (o : Occ S n) (ij : S.sim i j)
    (pp : 0 < p) (qp : 0 < Q) (q : third S.N ≤ Q) (e : S.N*Q^2*p=1) :
    (∫ t in S.J, cutForce S.N p (S.r i j t)) ≤
      (∫ t in S.J, cutForce S.N (4*p) (S.r i j t)) + 8*n*Q := by
  have np := S.hN
  obtain ⟨J,m,sub,b⟩ := restricted_cover S.t₀ S.t₁
    (o i j ij (4*p) (Q/2) (by positivity) (by positivity) (by linarith)
      (by linear_combination e)) (by positivity)
  let C := Q^2/p
  have cp : 0 < C := by unfold C; positivity
  have g : Integrable (J.indicator (fun _ => C)) (volume.restrict S.J) :=
    (show Integrable (fun _ => C) (volume.restrict S.J) from
      integrableOn_const isCompact_Icc.measure_lt_top.ne).indicator m
  have f := int_cut S i j (show 0 < 4*p by positivity)
  have u : ∀ t ∈ S.J, cutForce S.N p (S.r i j t) ≤
      cutForce S.N (4*p) (S.r i j t) + J.indicator (fun _ => C) t := by
    intro t ht
    by_cases h : S.r i j t ≤ 4*p
    · rw [indicator_of_mem (sub ⟨ht,h⟩)]
      exact (cut_maximum np pp e _).trans (le_add_of_nonneg_left (by unfold cutForce; positivity))
    · refine le_trans ?_ (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => cp.le) _))
      unfold cutForce
      rw [max_eq_right (by linarith : p ≤ S.r i j t),max_eq_right (le_of_not_ge h)]
  refine (setIntegral_mono_on (int_cut S i j pp) (f.add g) measurableSet_Icc u).trans ?_
  rw [integral_add' f g,integral_indicator_const C m,smul_eq_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right b cp.le).trans_eq ?_)
  unfold C
  field_simp
  ring

end Application

end Exceptional
end
end CoulombR12
