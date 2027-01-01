import CoulombR12.Hessian.Far

/-! A uniform estimate on the increments of the singular remainder. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Hessian
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace
variable {G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R C T s t r δ : ℝ} {x y : R3} {g : ℝ → PhasePoint → G}
  {P : Density T}

variable {p q : Point} (L : R3 →L[ℝ] G →L[ℝ] E)
  (h : CompactJet R C T g) (dp : 0 < δ) (hp : p ∈ zone T) (hq : q ∈ zone T)

def innerTerm (δ : ℝ) (g : ℝ → PhasePoint → G) (p : Point) (u : R3) (z : PhasePoint) :=
  L (coulombK z.1 - far δ z.1) (g p.1 (flipAt (p.2+u) z))

include h dp hp
omit [FiniteDimensional ℝ E] in
lemma at_int (u : R3) :
    Integrable (fun z : PhasePoint => L (far δ z.1) (g p.1 (flipAt (p.2+u) z))) := by
  have ht : (p.1,p.2+u) ∈ zone T := ⟨hp.1,trivial⟩
  have a := outer_int L h dp ht 0
  unfold outer profile at a
  simpa only [zero_add] using a

lemma inner_int (u : R3) : Integrable (innerTerm L δ g p u) := by
  have w := (h.int L hp.1 (p.2+u)).sub (at_int L h dp hp u)
  exact w.congr (Eventually.of_forall fun z => by
    rw [innerTerm,map_sub]
    rfl)

lemma identity (u : R3) :
    convK L g p.1 (p.2+u) - rest L δ g p u = ∫ z, innerTerm L δ g p u z := by
  rw [convK,rest_change,← integral_sub (h.int L hp.1 (p.2+u)) (at_int L h dp hp u)]
  exact integral_congr_ae (Eventually.of_forall fun z => by rw [innerTerm,map_sub];rfl)

lemma inner_diff (du : δ ≤ 1) (l : ∀ t ∈ Icc 0 T, ∀ z w, ‖g t z - g t w‖ ≤ C*‖z-w‖)
    (u : R3) : ‖(convK L g p.1 (p.2+u) - rest L δ g p u) -
      (convK L g p.1 (p.2+0) - rest L δ g p 0)‖ ≤
        2*‖L‖*C*weight R δ*‖u‖ := by
  rw [identity L h dp hp,identity L h dp hp,← integral_sub (inner_int L h dp hp u)
    (inner_int L h dp hp 0)]
  have a := (inner_int L h dp hp u).sub (inner_int L h dp hp 0)
  have b := (core_int R δ).const_mul (2*‖L‖*C*‖u‖)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono a.norm b ?_).trans_eq ?_)
  · intro z
    simp only [Pi.sub_apply,innerTerm,add_zero,← map_sub]
    by_cases hz : ‖z.2‖ ≤ R
    · have eq : ‖flipAt (p.2+u) z - flipAt p.2 z‖ = ‖u‖ := by
        change ‖((p.2+u-z.1,z.2) : PhasePoint) - (p.2-z.1,z.2)‖ = _
        simp [Prod.norm_def,sub_sub_sub_cancel_right]
      refine (Jet.act ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (near_bound dp du z hz) (norm_nonneg _))) (l _ hp.1 _ _)).trans_eq ?_
      rw [eq];ring
    have vanish (x : R3) : g p.1 (flipAt x z) = 0 := by
      by_contra ne
      exact hz ((norm_snd_le (flipAt x z)).trans (h.supp _ hp.1 _ ne))
    rw [vanish,vanish,sub_zero,map_zero,norm_zero]
    positivity [core_nn R δ z,h.pos]
  rw [integral_const_mul,weight];ring

end
end CoulombR12.Hessian
