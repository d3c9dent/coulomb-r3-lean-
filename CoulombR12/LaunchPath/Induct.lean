import CoulombR12.LaunchPath.Definition

/-! The constant depends on the common bin constant, the flow, the separation constant and the upper length. It does not depend on N or any individual test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (raw raw_m edge edge_m mass)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E A B : ℝ}
open PairIntegral (sep)

variable (b₀ : Rules F C n) (i j k : Bin n C)

lemma step (x w : PhasePoint) (P : Test) (h : Bin n C) (l : Bins n C)
    (an : 0 ≤ A)
    (prev : ∀ z Q, integrate b₀ i j k x l z Q ≤ ENNReal.ofReal (A*pay n)) :
    integrate b₀ i j k x (h::l) w P ≤ ENNReal.ofReal (A*mass F C*pay n) := by
  have pn := (LaunchPrice.positive b₀.np).2.2.2.2.2
  rw [integrate]
  have point (z : PhasePoint) (v : ℝ) :
      (if P z v then
        integrate b₀ i j k x l z (fun y t => admitted b₀ (terminal k l) h y z w t v) *
          edge F h z w v else 0) ≤ ENNReal.ofReal (A*pay n)*edge F h z w v := by
    split
    · exact mul_le_mul_left (prev _ _) _
    exact bot_le
  refine (lintegral_mono (fun z => lintegral_mono (point z))).trans ?_
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (PairIntegral.W_right F h b₀.cp_pos.le w) _).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma tail (x : PhasePoint) (l : Bins n C) (w : PhasePoint) (P : Test) :
    integrate b₀ i j k x l w P ≤
      ENNReal.ofReal (PathTriple.price F C * (mass F C)^l.length * pay n) := by
  induction l generalizing w P with
  | nil =>
    rw [List.length_nil,pow_zero,mul_one]
    exact start b₀ i j k x w P
  | cons h l ih =>
    rw [List.length_cons,pow_succ,←mul_assoc]
    exact step b₀ i j k x w P h l (mul_nonneg (PathTriple.price_nn F b₀.cp)
      (pow_nonneg (PairIntegral.mass_nn F C) _)) ih

theorem uniform (x w : PhasePoint) (l : Bins n C) {m : ℕ}
    (en : 0 ≤ E) (len : l.length+2 ≤ m) (separate : l = [] → sep n E x w) :
    cost b₀ i j x w l ≤ ENNReal.ofReal (coefficient F C E m * pay n) := by
  have pn := (LaunchPrice.positive b₀.np).2.2.2.2.2
  cases l with
  | nil =>
    exact (PathPair.two b₀ i j en (separate rfl)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) pn.le))
  | cons h r =>
    refine (tail b₀ i j h x r.reverse w _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ pn.le))
    refine le_trans (b:=PathTriple.price F C*(max 1 (mass F C))^m) ?_ (le_max_right ..)
    apply mul_le_mul_of_nonneg_left _ (PathTriple.price_nn F b₀.cp)
    rw [List.length_reverse]
    exact (pow_le_pow_left₀ (PairIntegral.mass_nn F C) (le_max_right (1:ℝ) _) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (by simp only [List.length_cons] at len;omega))

/-- Formula launch:W. The bound is independent of the number of particles,
the individual bins and endpoint phases, for fixed upper length m and E.
Only length two needs the initial phase separation. -/
theorem launch_W (x w : PhasePoint) (l : Bins n C) {m : ℕ}
    (en : 0 ≤ E) (len : l.length+2 ≤ m)
    (separate : l = [] → (n:ℝ)^(-(1/3:ℝ)) ≤ E*dist x w) :
    cost b₀ i j x w l ≤ ENNReal.ofReal
      (coefficient F C E m * ((LaunchPrice.base n)⁻¹)^2 * (n:ℝ)^(-Initial.ud)) := by
  rw [mul_assoc]
  exact uniform b₀ i j x w l en len separate

end
end CoulombR12.LaunchPath
