import CoulombR12.Returns.Force

/-! Stability in the L¹ norm of the additional forcing. Both orders of
the two times are needed to compare the terminal point and the initial preimage. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

def growth (P : Density T) := Real.exp (max 1 P.M * T)
lemma growth_pos (P : Density T) : 0 < growth P := Real.exp_pos _

lemma growth_one (P : Density T) (ht : 0 ≤ T) : 1 ≤ growth P :=
  Real.one_le_exp (mul_nonneg (zero_le_one.trans (le_max_left ..)) ht)

namespace Force
lemma phase_diff (B : RoughSpatialField) (H G : Force T) (t : ℝ) (x y : PhasePoint) :
    ‖B.phase H.g t x - B.phase G.g t y‖ ≤ max 1 B.lip * ‖x-y‖ + ‖H.g t - G.g t‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B.phase H.g t y) _).trans
    (add_le_add (B.phase_lipschitz H.g t x y) ?_)
  simp [RoughSpatialField.phase,Prod.norm_def]

theorem perturbation (P : Density T) (H G : Force T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z w : PhasePoint) :
    dist (H.go P s t z) (G.go P s t w) ≤
      (dist z w + ∫ r in Icc 0 T, ‖H.g r-G.g r‖) * growth P := by
  let B := Window.canonical P
  let x := ((B.flow hs H.int).atPhase z)
  let y := ((B.flow hs G.int).atPhase w)
  have cx : ContinuousOn x (Icc 0 T) := (B.flow hs H.int).continuousOn _
  have cy : ContinuousOn y (Icc 0 T) := (B.flow hs G.int).continuousOn _
  let K := max 1 B.lip
  have kn : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  let C := dist z w + ∫ r in Icc 0 T, ‖H.g r-G.g r‖
  have cn : 0 ≤ C := add_nonneg dist_nonneg (integral_nonneg fun _ => norm_nonneg _)
  let f := fun r => B.phase H.g r (x r)
  let g := fun r => B.phase G.g r (y r)
  have cg : IntegrableOn (fun r => ‖H.g r-G.g r‖) (Icc 0 T) := (H.int.sub G.int).norm
  rw [H.go_eq P hs ht,G.go_eq P hs ht,dist_eq_norm]
  refine le_trans (b:=C * Real.exp (K * |t-s|)) ?_ ?_
  · refine rough_gronwall_unordered hs kn cn (cx.sub cy).norm ?_ t ht
    intro u hu
    have sub := uIcc_subset_Icc hs hu
    have sub' := uIoc_subset_uIcc.trans sub
    have i : IntervalIntegrable f volume s u :=
      ((B.phase_integrable H.int cx).mono_set sub).intervalIntegrable
    have j : IntervalIntegrable g volume s u :=
      ((B.phase_integrable G.int cy).mono_set sub).intervalIntegrable
    have k : IntervalIntegrable (fun r => K * ‖x r-y r‖) volume s u :=
      ((continuousOn_const.mul (cx.sub cy).norm).mono sub).intervalIntegrable
    have eq : x u - y u = (z-w) + ∫ r in s..u, f r - g r := by
      rw [intervalIntegral.integral_sub i j]
      exact (congrArg₂ (· - ·) ((B.flow hs H.int).equation z u hu)
        ((B.flow hs G.int).equation w u hu)).trans (add_sub_add_comm ..)
    have b := setIntegral_mono_on (i.sub j).norm.def' (k.def'.add (cg.mono_set sub'))
      measurableSet_uIoc (fun r _ => phase_diff B H G r (x r) (y r))
    rw [integral_add' k.def' (cg.mono_set sub')] at b
    have a := setIntegral_mono_set cg (Eventually.of_forall fun _ => norm_nonneg _)
      sub'.eventuallySubset
    simp only [Pi.sub_apply]
    rw [eq]
    refine (norm_add_le ..).trans (add_le_add le_rfl
      (intervalIntegral.norm_integral_le_integral_norm_uIoc.trans b) |>.trans ?_)
    unfold C
    rw [dist_eq_norm]
    linarith
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) cn
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩) kn

theorem stability (H : Force T) (P : Density T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z : PhasePoint) : dist (H.go P s t z) (P.move s t z) ≤ H.cost * growth P := by
  simpa [cost,show (0 : Force T).g = fun _ => 0 from rfl] using
    perturbation P H 0 hs ht z z

theorem stability_pair (H : Force T) (P : Density T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z w : PhasePoint) :
    dist (H.go P s t z) (P.move s t w) ≤ (dist z w + H.cost) * growth P := by
  simpa [cost,show (0 : Force T).g = fun _ => 0 from rfl] using
    perturbation P H 0 hs ht z w

end Force

end Returns
end
end CoulombR12
