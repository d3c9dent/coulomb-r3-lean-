import CoulombR12.ClampedFlight.Reverse

/-! Only the absolute first moment enters propagation. No time separation or interval length restriction is used. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClampedFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b t s A D L : ℝ} {field : ℝ → R3 → R3} {force : ℝ → R3}

theorem ends (hL : 0 ≤ L) (hd : 0 ≤ D) (hA : 0 ≤ A)
    (Z : RoughLeg (uIcc a b) field force) (Y : RoughLeg (uIcc a b) field 0)
    (hi : IntegrableOn force (uIcc a b))
    (hLip : ∀ t ∈ uIcc a b, ∀ x y, ‖field t x - field t y‖ ≤ L * ‖x - y‖)
    (mass : (∫ t in uIcc a b, |t-a| * ‖force t‖) ≤ D)
    (hstart : ‖Z.x a - Y.x a‖ + ‖Z.v a + (∫ u in a..b, force u) - Y.v a‖ ≤ A) :
    ∀ t ∈ uIcc a b, ‖Z.x t - Y.x t‖ + ‖Z.v t + (∫ u in t..b, force u) - Y.v t‖ ≤
      (A+D) * Real.exp (|b-a| * (1+L)) := by
  let g := tail b force
  have hg : ContinuousOn g (uIcc a b) := tail_cont hi
  have pay : (∫ t in uIcc a b, ‖g t‖) ≤ D := (tail_charge hi).trans mass
  have hi' (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
      IntervalIntegrable force volume x y :=
    (hi.mono_set (uIcc_subset_uIcc hx hy)).intervalIntegrable
  have hcorrect : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
      (Z.v t + g t) - (Z.v s + g s) = ∫ u in s..t, field u (Z.x u) := by
    intro s hs t ht
    have hvel := Z.v_equation s hs t ht
    rw [intervalIntegral.integral_add (Z.field_integrable s hs t ht) (hi' s t hs ht)] at hvel
    have he := intervalIntegral.integral_add_adjacent_intervals (hi' s t hs ht) (hi' t b ht right_mem_uIcc)
    calc
      _ = (Z.v t - Z.v s) + ((∫ u in t..b, force u) - ∫ u in s..b, force u) := by
        dsimp [g,tail]
        abel
      _ = _ := by rw [hvel, ← he]; abel
  rcases le_total a b with hab|hab
  · have sub : Icc a b ⊆ uIcc a b := Icc_subset_uIcc
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    intro t ht
    have p : (∫ r in a..b, ‖g r‖) ≤ D := by
      rwa [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,←uIcc_of_le hab]
    exact forward hab hL hd hA (Z.restrict sub) (Y.restrict sub)
      (fun r hr => hLip r (sub hr)) g (hg.mono sub)
      (fun s hs t ht => hcorrect s (sub hs) t (sub ht)) p hstart t
      (by rwa [uIcc_of_le hab] at ht)
  have sub : Icc b a ⊆ uIcc a b := (uIcc_of_ge hab).symm ▸ subset_rfl
  rw [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
  intro t ht
  have p : (∫ r in b..a, ‖g r‖) ≤ D := by
    rwa [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc,←uIcc_of_ge hab]
  exact backward hab hL hd hA (Z.restrict sub) (Y.restrict sub)
    (fun r hr => hLip r (sub hr)) g (hg.mono sub)
    (fun s hs t ht => hcorrect s (sub hs) t (sub ht)) p hstart t
    (by rwa [uIcc_of_ge hab] at ht)

end
end CoulombR12.ClampedFlight
