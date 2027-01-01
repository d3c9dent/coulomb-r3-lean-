import CoulombR12.Fan.Atlas
import CoulombR3.Section2.FanPresent

/-! The time spent close by two distinct members of an interacting test group is of order r*N^(1/3). -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


theorem distinct (B : IntervalBackground) (rn : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ e, Net B n e → e.left ≠ e.right →
      volume.real (together e.time (scope n R) (left e) (right e)) ≤ allowance n := by
  obtain ⟨C,cp,g⟩ := testGroup_close_volume (bulkKStar β₀) B.L0 1 B.C0 B.Emax
    B.hL0 zero_le_one (by linarith [B.hC0]) B.hEmax
  filter_upwards [absorb (C*(3*swept R)) (show -(0.36:ℝ)+1/3 < -0.01 by norm_num),
    eventually_gt_atTop 0] with n l hn e m ne
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have p : 0 < scope n R := by unfold scope swept; positivity [short_pos np]
  obtain ⟨h,_,N,t,v,c,a,b,_⟩ := m
  have z := g _ h e.group v b c a e.right e.left ⟨e.sameClass.symm,Ne.symm ne⟩ (scope n R) p
  have sub : together e.time (scope n R) (left e) (right e) ⊆
      {s | s ∈ e.group.J ∧ e.group.r e.right e.left s ≤ scope n R} := by
    rintro s ⟨v,w⟩
    refine ⟨by rw [GroupSystem.J,e.group.ht₀,t]; exact v,?_⟩
    simpa only [left,right,FanEndpointPair.clampedPhase,fanClamp_eq v,dist_eq_norm,GroupSystem.r]
      using w
  have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono sub).trans z)
  rw [N,ENNReal.toReal_ofReal (by positivity),scope,short,←mul_assoc C, mul_assoc (C * (3*swept R)),← Real.rpow_add np] at q
  exact q.trans l

end
end CoulombR12.Fan
