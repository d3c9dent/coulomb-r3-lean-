import CoulombR12.Marks.Volterra

/-! A single-label position comparison with the mutual force retained. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
open Individual

def rate (P : GroupSystem n) (i j : Fin n) (t : ℝ) := (P.N * P.r i j t ^ 2)⁻¹

theorem rate_eq (P : GroupSystem n) (i j : Fin n) (t : ℝ) :
    rate P i j t = ‖bulkPairForce P i j t‖ := by rw [norm_bulkPairForce,rate,mul_inv]

theorem rate_cont (hP : IsPhysicalSystem B S w s P) (ne : i ≠ j) :
    ContinuousOn (rate P i j) (Icc 0 s) := by
  simp_rw [funext (rate_eq P i j)]
  exact (continuousOn_bulkPairForce hP ne).norm

theorem physical (hP : IsPhysicalSystem B S w s P) (ne : i ≠ j) (ht : t ∈ Icc 0 s)
    (an : 0 ≤ A) (corr : ∀ u ∈ Icc 0 t, ‖g B P i j u‖ ≤ A) :
    ‖P.x i t - S.Y i t w‖ ≤ (A + weighted (rate P i j) t) * Real.exp B.L0 := by
  have sub : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  have st := hP.2.1
  have c : ContinuousOn (fun a => ‖P.x i a - S.Y i a w‖) (Icc 0 s) := by
    have cu := P.hx_cont i
    rw [hP.2.2.1,hP.2.2.2.1] at cu
    exact (cu.sub ((S.continuousOn_Y i w).mono (Icc_subset_Icc_right st))).norm
  have vel := intervalIntegrable_physical_v_sub_background hP i
  have y : uIcc 0 t ⊆ uIcc 0 s := by rw [uIcc_of_le ht.1,uIcc_of_le hP.1]; exact sub
  refine position ht.1 (ht.2.trans (st.trans B.hT_le_one)) an B.hL0
    ((rate_cont hP ne).mono sub) (fun _ _ => by rw [rate_eq]; positivity)
    (c.mono sub) (vel.mono_set y) (fun a l => congrArg norm
      (physical_x_sub_background_eq hP i l.1 (sub l).2)) ?_
  intro u hu
  have r := sub hu
  have y' : uIcc 0 u ⊆ uIcc 0 s := by
    rw [uIcc_of_le hu.1,uIcc_of_le hP.1]
    exact Icc_subset_Icc_right r.2
  rw [physical_v_sub_background_eq hP i {j} (by simp [ne]) r.1 r.2]
  simp only [Finset.sum_singleton]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (corr u hu) ?_)) ?_)
  · simp_rw [rate_eq]
    exact intervalIntegral.norm_integral_le_integral_norm hu.1
  · have x := (intervalIntegrable_bulkE hP i).mono_set y'
    have d : IntervalIntegrable (fun v => B.E v (S.Y i v w)) volume 0 s :=
      intervalIntegrable_characteristicE hP.1 st i
    have k := (c.intervalIntegrable_of_Icc (μ := volume) hP.1).mono_set y'
    exact (intervalIntegral.norm_integral_le_integral_norm hu.1).trans
      (intervalIntegral.integral_mono_on hu.1 (x.sub (d.mono_set y')).norm
        (k.const_mul B.L0) (fun v _ => B.hE_lip_global v _ _))

theorem near_flights (hP : IsPhysicalSystem B S w s P) (e : LocalEdge P)
    (ht : t ∈ Icc 0 P.t₁) :
    ‖S.Y e.left t w - S.Y e.right t w‖ ≤ Repeat.radius e t +
      (signal B e P.t₁ + 2 * weighted (rate P e.left e.right) t) * Real.exp B.L0 := by
  let i := e.left
  let j := e.right
  have ne : i ≠ j := e.property.2.2
  have h : t ∈ Icc 0 s := hP.2.2.2.1 ▸ ht
  have x (a b : Fin n) (l : a ≠ b) :
      ‖P.x a t - S.Y a t w‖ ≤ (magnitude B P a b P.t₁ +
        weighted (rate P a b) t) * Real.exp B.L0 := by
    have z := (Individual.size hP a b (ht.1.trans ht.2) le_rfl).2
    exact physical hP l h ((norm_nonneg _).trans (z t ht))
      (fun u m => z u (Icc_subset_Icc_right ht.2 m))
  have y := x j i ne.symm
  have r : rate P j i = rate P i j := by unfold rate; rw [P.r_symm j i]
  rw [r] at y
  have p := dist_triangle (S.Y i t w) (P.x i t) (S.Y j t w)
  have q := dist_triangle (P.x i t) (P.x j t) (S.Y j t w)
  simp only [dist_eq_norm] at p q
  rw [norm_sub_rev (S.Y i t w) (P.x i t)] at p
  change ‖S.Y i t w - S.Y j t w‖ ≤ ‖P.x i t - P.x j t‖ +
    (magnitude B P i j P.t₁ + magnitude B P j i P.t₁ + 2 * weighted (rate P i j) t) * _
  linarith only [x i j ne,y,p,q]

end Passages.Marks
end
end CoulombR12
