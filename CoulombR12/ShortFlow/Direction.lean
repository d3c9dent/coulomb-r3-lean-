import CoulombR12.ShortFlow.Conjugate

/-! Both possible free directions at an edge attaining the largest propagated radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ShortFlow
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {i j : R3}

lemma velocity (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (small : |t-s| ≤ Local.localTime F.M)
    (same : (coast F s x).1 = (coast F s z).1) :
    14/15*|t-s| * ‖(coast F s x).2-(coast F s z).2‖ ≤
      ‖(coast F t x).1 - (coast F t z).1‖ := by
  have l := Local.flow_expansion F.field (extInt (0:Force T)) hs ht small
    (coast F s x).1 (coast F s x).2 (coast F s z).2
  rw [Prod.mk.eta,show ((coast F s x).1,(coast F s z).2) = coast F s z from
    Prod.ext same rfl] at l
  simp only [coast,orbit_eq F 0 hs,orbit_eq F 0 ht,run] at l ⊢
  rw [show F.field = Window.canonical F.toDensity from rfl] at l
  rw [(Window.canonical F.toDensity).flow_restart (zero_mem F) hs ht,(Window.canonical F.toDensity).flow_restart (zero_mem F) hs ht] at l
  exact l

def along (k : Bool) (x : R3) : PhasePoint := if k then (0,x) else (x,0)
def factor (k : Bool) (s t : ℝ) := if k then |t-s| else 1
def side (k : Bool) (p q : ℝ) := if k then q else p

lemma norm_along (k : Bool) (x : R3) : ‖along k x‖ = ‖x‖ := by
  cases k <;> simp [along,Prod.norm_def]

lemma direction (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (small : |t-s| ≤ Local.localTime F.M) (tiny : gain F*|t-s| ≤ 1/4)
    (k : Bool) (start : coast F s x-coast F s z = along k i) :
    ‖coast F t x-coast F t z‖ ≤ gain F * ‖i‖ ∧
    3/4*factor k s t*‖i‖ ≤ ‖(coast F t x-coast F t z).1‖ := by
  refine ⟨(travel_bound F hs ht x z).trans_eq (by rw [start,norm_along]),?_⟩
  cases k
  · have m := travel F hs ht x z
    rw [start,norm_along] at m
    change ‖(coast F t x-coast F t z).1-i‖ ≤ _ at m
    rw [norm_sub_rev] at m
    change 3/4*1*‖i‖ ≤ _
    linarith only [norm_le_norm_sub_add i (coast F t x-coast F t z).1,m,
      mul_le_mul_of_nonneg_right tiny (norm_nonneg i)]
  have a : (coast F s x).1 = (coast F s z).1 := sub_eq_zero.mp (congrArg Prod.fst start)
  have h := velocity hs ht small a
  rw [show (coast F s x).2-(coast F s z).2 = i from congrArg Prod.snd start] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ)/4 ≤ 14/15) (abs_nonneg _)) (norm_nonneg i)) h

lemma Sizes.cap_side (h : Sizes C p q) (k : Bool) : side k p q ≤ C^2 := by
  cases k
  · exact h.shape.trans ((mul_le_mul_of_nonneg_left h.cap (zero_le_one.trans h.cp)).trans_eq
      (sq C).symm)
  exact h.cap.trans (le_self_pow₀ h.cp (by decide))

end
end CoulombR12.ShortFlow
