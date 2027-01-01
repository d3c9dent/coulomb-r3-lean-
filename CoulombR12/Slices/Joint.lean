import CoulombR12.Shooting.Rank

/-! Joint differentiability from a continuous spatial derivative and a one-sided time derivative. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Slices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r p K c d : ℝ} {x y : E} {A : U →L[ℝ] E} {H D : Set E}
open Shooting

omit [FiniteDimensional ℝ E] in
theorem joint {I : Set ℝ} {F : E × ℝ → R3} {J : E × ℝ → E →L[ℝ] R3} {t : ℝ} {w : R3}
    (dif : ∀ x t, t ∈ I → HasFDerivAt (fun y => F (y,t)) (J (x,t)) x)
    (cj : Continuous J) 
    (dt : HasDerivWithinAt (fun s => F (x,s)) w I t) :
    HasFDerivWithinAt F (column (J (x,t)) w) (univ ×ˢ I) (x,t) := by
  let W := (univ : Set E) ×ˢ I
  have b : Tendsto Prod.snd (𝓝[W] (x,t)) (𝓝[I] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ hz => hz.2⟩
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε ep
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (cj.continuousAt (x:=(x,t))) _ (half_pos ep)
  have k := Asymptotics.isLittleO_iff.mp
    (hasFDerivWithinAt_iff_isLittleO.mp dt.hasFDerivWithinAt) (half_pos ep)
  filter_upwards [b.eventually k,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x,t) hδ),
    eventually_mem_nhdsWithin] with z l m n
  obtain ⟨y,s⟩ := z
  change ‖F (x,s)-F (x,t)-(s-t) • w‖ ≤ ε/2 * ‖s-t‖ at l
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at m
  have l' := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f':=fun z => J (z,s)) (φ:=J (x,t)) (C:=ε/2)
    (fun z _ => (dif z s n.2).hasFDerivWithinAt)
    (fun z hz => by
      rw [← dist_eq_norm]
      exact (h (show dist (z,s) (x,t) < δ by rw [Prod.dist_eq]; exact max_lt hz m.2)).le)
    (mem_ball_self hδ) (show y ∈ ball x δ from m.1)
  change ‖F (y,s)-F (x,t)-(J (x,t) (y-x)+(s-t) • w)‖ ≤ ε * ‖(y-x,s-t)‖
  rw [show F (y,s)-F (x,t)-(J (x,t) (y-x)+(s-t) • w) =
    (F (y,s)-F (x,s)-J (x,t) (y-x))+(F (x,s)-F (x,t)-(s-t) • w) by abel,
    Prod.norm_def]
  apply (norm_add_le _ _).trans
  linarith only [l,l',mul_le_mul_of_nonneg_left (le_max_left ‖y-x‖ ‖s-t‖) ep.le,
    mul_le_mul_of_nonneg_left (le_max_right ‖y-x‖ ‖s-t‖) ep.le]

end
end CoulombR12.Slices
