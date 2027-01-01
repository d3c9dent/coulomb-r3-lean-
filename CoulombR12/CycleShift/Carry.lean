import CoulombR12.CycleShift.Slide

/-! Transport a phase error from any retained date through the full signed interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleShift
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Sync PinMoment Repeat TreeVolume Restoration
open CycleVisit (coast gain gp)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Returns.Force.go Density.move
variable {n : ℕ} {P : GroupSystem n} {a T s t W C x r : ℝ}
    {F : FlowData a T} {i : Fin n} {Z : PhasePoint}

def Follows (F : FlowData a T) (P : GroupSystem n) (i : Fin n) (W : ℝ) :=
  ∀ t ∈ Icc (-a) P.t₁, ‖sep F P i (history P 0 i) t‖ ≤ W

lemma follows (h : 0 ≤ W)
    (q : ∀ t ∈ Icc 0 P.t₁,
      dist (history P t i) (F.toDensity.move 0 t (history P 0 i)) ≤ W) :
    Follows F P i W := by
  intro t m
  rcases lt_or_ge t 0 with b|b
  · rw [sep_at,pin,max_eq_right b.le,CycleVisit.initial,sub_self]
    simpa [castPin] using h
  rw [sep_pos b,CycleVisit.pos F b,← dist_eq_norm,dist_comm]
  exact q t ⟨b,m.2⟩

lemma shift (ht₁ : P.t₁ ≤ T) (f : Follows F P i W) (hs : s ∈ Icc (-a) P.t₁)
    (ht : t ∈ Icc (-a) P.t₁) (Z : PhasePoint) :
    ‖sep F P i Z t‖ ≤ gain F * (‖sep F P i Z s‖ + W) + W := by
  have a : ‖coast F s Z - coast F s (history P 0 i)‖ ≤ ‖sep F P i Z s‖ + W := by
    rw [← sub_sub_sub_cancel_right _ _ (actual P i s)]
    exact (norm_sub_le ..).trans (add_le_add le_rfl (f s hs))
  have b := CycleVisit.travel_bound F (Icc_subset_Icc_right ht₁ hs)
    (Icc_subset_Icc_right ht₁ ht) Z (history P 0 i)
  unfold sep
  exact (norm_sub_le_norm_sub_add_norm_sub _ (coast F t (history P 0 i)) _).trans
    (add_le_add (b.trans (mul_le_mul_of_nonneg_left a (gp F).le)) (f t ht))

def amp (F : FlowData a T) := 3+3*gain F
lemma amp_ge (F : FlowData a T) : 1 ≤ amp F := by unfold amp; linarith [gp F]

lemma step (ht₁ : P.t₁ ≤ T) (f : Follows F P i W) (hs : s ∈ Icc (-a) P.t₁)
    (ht : t ∈ Icc (-a) P.t₁) (h : ‖sep F P i Z s‖ ≤ C + x)
    (l : x + W ≤ C) (w : 0 ≤ x) (p : 0 ≤ W) :
    ‖sep F P i Z t‖ ≤ C * amp F := by
  refine (shift ht₁ f hs ht Z).trans ?_
  unfold amp
  have a : ‖sep F P i Z s‖ + W ≤ 3*C := by linarith
  linarith [mul_le_mul_of_nonneg_left a (gp F).le]

end
end CoulombR12.CycleShift
