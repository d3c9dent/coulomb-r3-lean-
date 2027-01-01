import CoulombR12.ProbeDetails.Band
import CoulombR12.ImpulseDetails.Ordered

/-! Integrals on every measurable subwindow of a clipped speed shell and the squared second-power integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ProbeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ : ℝ} {i : Fin k} {X V Y U : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

theorem occupation (B : VlasovBackground) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 256 ≤ n → ∀ {R}, ProbeScaleOK n R →
      ∀ s ∈ Icc 0 B.T, ∀ {k} (P : GroupSystem k), Probe B n K R s P →
      ∀ i, ∀ Y U, Characteristic B s Y U →
      ∀ Q : ℝ, 0 < Q → ∀ J : Set ℝ, MeasurableSet J →
      let H := J ∩ good s R Q (P.x i) (P.v i) Y U
      let I := fun ν : ℕ => ∫⁻ t in H, ENNReal.ofReal ((probeR (P.x i) Y t ^ ν)⁻¹)
      I 2 ≤ ENNReal.ofReal (8*C/R) ∧ I 3 ≤ ENNReal.ofReal (16*C*Q/R^2) ∧
        (I 2)^2 ≤ ENNReal.ofReal (8*C/Q)*I 3 := by
  obtain ⟨C,cp,d⟩ := duration B K
  refine ⟨C,cp,?_⟩
  intro n ns R ok s st k P h i Y U z Q qp J mj H I
  have r := ok.1
  have x := P.hx_cont i
  have v := P.hv_cont i
  rw [h.start,h.finish] at x v
  have m : MeasurableSet H := mj.inter (measurable_good r x v z.yc z.uc Q)
  have sub : H ⊆ Icc 0 s := fun _ ht => ht.2.1.1
  have mr : Measurable (H.indicator (probeR (P.x i) Y)) := by
    convert ((continuousOn_probeR x z.yc).mono sub).measurable_piecewise
      (continuousOn_const (c:=(0:ℝ))) m using 1
    ext t
    by_cases e : t ∈ H <;> simp [Set.piecewise,e]
  have l : H ⊆ {t | R/(2*Q) ≤ probeR (P.x i) Y t} := fun _ ht => lower r ht.2
  have b : 0 < R/(2*Q) := by positivity
  have u (p : ℝ) (_ : 0 < p) :
      volume (H ∩ {t | probeR (P.x i) Y t ≤ p}) ≤ ENNReal.ofReal (C*p/Q) := by
    by_cases a : R/(2*Q) ≤ p
    · refine (measure_mono ?_).trans (d ns ok s st P h i Y U z Q p qp a)
      exact fun _ ht => ⟨ht.1.2.1,ht.2⟩
    have en : H ∩ {t | probeR (P.x i) Y t ≤ p} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ht => a (le_trans (l ht.1) ht.2)
    rw [en,measure_empty]
    exact bot_le
  obtain ⟨e,w⟩ := ImpulseDetails.ordered m mr (fun _ ht => b.trans_le (l ht)) cp.le qp u
  have r₂ := e _ b 2 le_rfl
  have r₃ := e _ b 3 (by decide)
  rw [inter_eq_self_of_subset_left l] at r₂ r₃
  refine ⟨r₂.trans_eq ?_,r₃.trans_eq ?_,w⟩
  · congr 1
    norm_num
    field_simp
    ring
  · congr 1
    norm_num
    field_simp
    ring

end
end CoulombR12.ProbeDetails
