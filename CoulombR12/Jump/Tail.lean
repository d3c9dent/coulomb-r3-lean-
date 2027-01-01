import CoulombR12.Returns.Stability

/-! Only the impulse on the traversed time interval contributes to the zero-time error. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
attribute [local irreducible] Force.go

theorem subinterval (P : Density T) (H G : Force T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z w : PhasePoint) :
    dist (H.go P s t z) (G.go P s t w) ≤
      (dist z w + ∫ r in uIcc s t, ‖H.g r-G.g r‖) * growth P := by
  let B := Window.canonical P
  let x := ((B.flow hs H.int).atPhase z)
  let y := ((B.flow hs G.int).atPhase w)
  have cx : ContinuousOn x (Icc 0 T) := (B.flow hs H.int).continuousOn _
  have cy : ContinuousOn y (Icc 0 T) := (B.flow hs G.int).continuousOn _
  let K := max 1 B.lip
  have kn : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  let C := dist z w + ∫ r in uIcc s t, ‖H.g r-G.g r‖
  have cn : 0 ≤ C := add_nonneg dist_nonneg (integral_nonneg fun _ => norm_nonneg _)
  let f := fun r => B.phase H.g r (x r)
  let g := fun r => B.phase G.g r (y r)
  have cg : IntegrableOn (fun r => ‖H.g r-G.g r‖) (Icc 0 T) := (H.int.sub G.int).norm
  rw [H.go_eq P hs ht,G.go_eq P hs ht,dist_eq_norm]
  refine le_trans (b:=C * Real.exp (K * |t-s|)) ?_ ?_
  · have st := uIcc_subset_Icc hs ht
    refine rough_gronwall_unordered (a:=min s t) (b:=max s t) left_mem_uIcc kn cn
      ((cx.sub cy).norm.mono st) ?_ t right_mem_uIcc
    intro u h
    have hu := st h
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
      measurableSet_uIoc (fun r _ => Force.phase_diff B H G r (x r) (y r))
    rw [integral_add' k.def' (cg.mono_set sub')] at b
    have a := setIntegral_mono_set (cg.mono_set st) (Eventually.of_forall fun _ => norm_nonneg _)
      (uIoc_subset_uIcc.trans (uIcc_subset_uIcc left_mem_uIcc h)).eventuallySubset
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

theorem tail_bound (P : Density T) (H : Force T) (hs : s ∈ Icc 0 T) (z w : PhasePoint)
    (f : ∫ r in Icc 0 s, ‖H.g r‖ ≤ q) :
    dist (H.go P s 0 z) (P.move s 0 w) ≤ (dist z w + q) * growth P := by
  have i := subinterval P H 0 hs (left_mem_Icc.mpr (hs.1.trans hs.2)) z w
  rw [uIcc_of_ge hs.1] at i
  simpa [show (0 : Force T).g = fun _ => 0 from rfl] using i.trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (by simpa [show (0 : Force T).g = fun _ => 0 from rfl] using f :
        ∫ r in Icc 0 s, ‖H.g r-(0:Force T).g r‖ ≤ q)) (growth_pos P).le)


end
end CoulombR12.Jump
