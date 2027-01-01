import CoulombR12.CycleShift.Tree
import CoulombR12.CoreForce.Field

/-! Restart the forced comparison at arbitrary signed times, with a force-independent factor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleDrift
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Sync PinMoment Repeat TreeVolume
open Restoration (castPin)
open CycleVisit (gain gp)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Returns.Force.go Density.move
variable {n : ℕ} {P : GroupSystem n} {a T s t W C x r : ℝ}
    {F : FlowData a T} {i : Fin n} {Z : PhasePoint}
open CycleLocal Returns
open CycleShift (amp amp_ge)
variable {U : Force T}

def coast (F : FlowData a T) (U : Force T) := orbit F.toDensity U
def sep (F : FlowData a T) (P : GroupSystem n) (i : Fin n) (U : Force T) (Z : PhasePoint) (t : ℝ) :=
  coast F U t Z - actual P i t

lemma travel_bound (F : FlowData a T) (U : Force T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (Z Z' : PhasePoint) :
    ‖coast F U t Z - coast F U t Z'‖ ≤ gain F * ‖coast F U s Z - coast F U s Z'‖ := by
  simp only [coast,orbit_eq F U hs,orbit_eq F U ht,CycleLocal.run]
  let B := Window.canonical F.toDensity
  have m := (B.flow_uniform_lip hs ht (extInt U)).norm_sub_le
    ((CycleLocal.run F U).atPhase Z s) ((CycleLocal.run F U).atPhase Z' s)
  unfold CycleLocal.run at m
  rw [B.flow_restart (zero_mem F) hs ht,B.flow_restart (zero_mem F) hs ht] at m
  exact m

lemma initial (F : FlowData a T) (U : Force T) (Z : PhasePoint) : coast F U 0 Z = Z := by
  rw [coast,orbit_eq F U (zero_mem F)]
  exact (CycleLocal.run F U).initial (zero_mem F) Z

lemma start : sep F P i U Z 0 = Z - history P 0 i := by
  rw [sep,initial,actual,pin,max_self]
  simp [castPin]

def Follows (F : FlowData a T) (P : GroupSystem n) (i : Fin n) (U : Force T) (W : ℝ) :=
  ∀ t ∈ Icc (-a) P.t₁, ‖sep F P i U (history P 0 i) t‖ ≤ W

lemma follows (w : 0 ≤ W) (f : CoreForce.Follows F P i U W) : Follows F P i U W := by
  intro t m
  rcases lt_or_ge t 0 with h|h
  · rw [sep,coast,drift _ _ h,actual,pin,max_eq_right h.le]
    have q : Background.shear t (history P 0 i) = castPin t (history P 0 i) := by
      rw [castPin,min_eq_left h.le]; rfl
    rwa [q,sub_self,norm_zero]
  rw [sep,coast,direct _ _ h,actual,pin,max_eq_left h]
  have q : castPin t (history P t i) = history P t i := by
    simp [castPin,min_eq_right h]
  rw [q,←dist_eq_norm,dist_comm]
  exact f _ ⟨le_rfl,h.trans m.2⟩ _ ⟨h,m.2⟩

lemma shift (ht₁ : P.t₁ ≤ T) (f : Follows F P i U W) (hs : s ∈ Icc (-a) P.t₁)
    (ht : t ∈ Icc (-a) P.t₁) (Z : PhasePoint) :
    ‖sep F P i U Z t‖ ≤ gain F * (‖sep F P i U Z s‖ + W) + W := by
  have a : ‖coast F U s Z - coast F U s (history P 0 i)‖ ≤ ‖sep F P i U Z s‖ + W := by
    rw [← sub_sub_sub_cancel_right _ _ (actual P i s)]
    exact (norm_sub_le ..).trans (add_le_add le_rfl (f s hs))
  have b := travel_bound F U (Icc_subset_Icc_right ht₁ hs)
    (Icc_subset_Icc_right ht₁ ht) Z (history P 0 i)
  unfold sep
  exact (norm_sub_le_norm_sub_add_norm_sub _ (coast F U t (history P 0 i)) _).trans
    (add_le_add (b.trans (mul_le_mul_of_nonneg_left a (gp F).le)) (f t ht))

lemma step (ht₁ : P.t₁ ≤ T) (f : Follows F P i U W) (hs : s ∈ Icc (-a) P.t₁)
    (ht : t ∈ Icc (-a) P.t₁) (h : ‖sep F P i U Z s‖ ≤ C + x)
    (l : x + W ≤ C) (w : 0 ≤ x) (p : 0 ≤ W) :
    ‖sep F P i U Z t‖ ≤ C * amp F := by
  refine (shift ht₁ f hs ht Z).trans ?_
  unfold CycleShift.amp
  have a : ‖sep F P i U Z s‖ + W ≤ 3*C := by linarith
  linarith [mul_le_mul_of_nonneg_left a (gp F).le]


end
end CoulombR12.CycleDrift
