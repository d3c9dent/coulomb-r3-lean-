import CoulombR12.FlightDetails.Pullback

/-! The gradient estimate at each Picard step, quantified over the actual short-time iteration constructed in the classical existence proof. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

open CoulombR3.Section4.InitialWindow
open Box Jet
variable {g : ℝ → PhasePoint → ℝ} {D B : ℝ}

open C11 (Datum radius normalize)

/-- The exact weighted gradient bound for each iterate, with no
uniform-in-time replacement of the coefficient inside the exponential. -/
theorem picard_gradient (I : Datum) (A : Seed I.p R L) (ht : t ∈ Icc 0 T)
    (he : T ≤ radius R L) (n : ℕ) :
    let hk := C11.short he
    let f := iter A hk
    (⨆ z, dn (fderiv ℝ (f (n+1) t) z)) ≤
      Window.grad I * Real.exp (∫ s in (0:ℝ)..t, 1+size (f n) s) := by
  intro hk f
  obtain ⟨D,hD⟩ := normalize A I.regular
  let C := max L (cost 2 L)
  let W := cost 2 (C11.vecBound C R)
  have hw : W*T ≤ 1 := by
    have h' : T*(|W|+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (he.trans (min_le_right ..))
    linarith [ht.1.trans ht.2,mul_le_mul_of_nonneg_right (le_abs_self W) (ht.1.trans ht.2)]
  have H := C11.iterates_good A hk hD (C:=C) (le_max_left ..)
    (le_max_left ..) (le_max_right ..) hw
  have V : Box R L T (f n) := (A.seq hk n).property
  have cp := (Window.grad_pos I).le
  apply ciSup_le
  intro z
  apply grad_of_slope ((H (n+1) t ht).df z) (mul_nonneg cp (Real.exp_pos _).le)
  intro x y
  change ‖I.p (V.back t x)-I.p (V.back t y)‖ ≤ _
  rw [V.back_eq ht,V.back_eq ht]
  refine (Window.initial_slope I _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (pullback V (le_max_left ..) (H n) ht x y) cp).trans_eq
    (by ring)

end
end CoulombR12.FlightDetails
