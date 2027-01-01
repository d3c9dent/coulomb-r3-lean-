import CoulombR12.Angular.Energy

/-! The transported angular gap, velocity support and spatial density bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Angular
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Isometries (Invariant)
open Radial (coeff mass nonneg unit profile)
variable {I : Initial} {X V : ℝ → R3} {f g : ℝ → ℝ}
set_option synthInstance.maxSize 8192

def Separated (f : PhasePoint → ℝ) := ∀ z, f z ≠ 0 → 1 ≤ spin z

theorem transported (h : Invariant (P.f 0)) (k : Separated (P.f 0))
    (ht : t ∈ Icc 0 T) (ne : P.f t z ≠ 0) :
    1 ≤ spin z ∧ ‖z.2‖ ≤ ‖(P.move t 0 z).2‖ + 1 := by
  have tn := ht.1.trans ht.2
  have o := left_mem_Icc.mpr tn
  let w := P.move t 0 z
  let F := trajectory P h tn w
  have a : F.state 0 = w := P.move_self o w
  have b : F.state t = z := P.inverse_move ht o z
  have l : 1 ≤ spin (F.state 0) := by
    rw [a]
    exact k w ((P.move_conserves ht o z).trans_ne ne)
  refine ⟨by rw [← b,F.conserve ht]; exact l,?_⟩
  have y : ‖(F.state t).2‖ ≤ ‖(F.state 0).2‖ + 1 := F.velocity l ht
  rw [a,b] at y
  exact y

variable {D : C11.Datum}

lemma speed (h : Invariant D.p) (k : Separated D.p) (e : P.f 0 = D.p)
    (ht : t ∈ Icc 0 T) (ne : P.f t z ≠ 0) : ‖z.2‖ ≤ Window.speed D + 1 := by
  have u := transported (P:=P) (by rwa [e]) (by rwa [e]) ht ne
  have o := left_mem_Icc.mpr (ht.1.trans ht.2)
  exact u.2.trans (add_le_add_left (Window.speed_bound (I:=D) (z:=P.move t 0 z)
    (by rw [← e,P.move_conserves ht o]; exact ne)) _)

lemma spatial (h : Invariant D.p) (k : Separated D.p) (e : P.f 0 = D.p)
    (ht : t ∈ Icc 0 T) (x : R3) :
    rho (P.f t) x ≤ Window.height D * Window.vol D := by
  refine (le_abs_self _).trans (Window.trial_int (I:=D) (f:=fun v => P.f t (x,v))
    (fun v => speed h k e ht (z:=(x,v))) (fun v => ?_))
  rw [Real.norm_of_nonneg (P.nonneg _ ht _)]
  exact Window.uniform P ht e _

end
end CoulombR12.Angular
