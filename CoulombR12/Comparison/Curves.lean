import CoulombR12.Comparison.Tests

/-! The true launch and a target continuing the true motion imply the projected test for any permissible spatial translation. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

variable {S : Threshold W (Initial.law F.extended)} {X Y : Curve}
    {V₁ V₂ : ℝ → PhasePoint} {x : R3}
namespace Check
variable (w : Check F S c d D C n)

def accepted (m : ℕ) (s : ℝ) (X : Curve) :=
  (w.gate m).actual s X ∧ ∃ Z ∈ good F.toDensity D (radius n) m, EqOn Z X (Icc 0 s)

theorem on_prefix (hs : s ∈ Icc 0 T) (l : w.accepted m s X) (r : w.accepted m s Y)
    (i : ∀ t ∈ Icc 0 s, dist (V₁ t).1 (X t) ≤ error n)
    (j : ∀ t ∈ Icc 0 s, dist (V₂ t).1 (Y t) ≤ error n)
    (b : ‖x‖ ≤ Jump.width C n) :
    (w.gate m).Prefix V₁ x (fun t => (V₂ t).1) s := by
  obtain ⟨Z,g,k⟩ := r.2
  refine ⟨hs,⟨X,?_,l.1⟩,Z,g,?_⟩
  · intro t ht
    have v : dist ((V₁ t).1+x) (V₁ t).1 ≤ Jump.width C n := by
      rw [dist_eq_norm,add_sub_cancel_left]
      exact b
    exact (dist_triangle ..).trans ((add_le_add v (i t ht)).trans
      ((add_comm _ _).trans_le w.scale.space))
  intro t ht
  rw [k ht]
  exact (j t ht).trans ((le_add_of_nonneg_right ((norm_nonneg x).trans b)).trans w.scale.space)

end Check

end
end CoulombR12.Comparison
