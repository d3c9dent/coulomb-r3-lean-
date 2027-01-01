import CoulombR12.PairIntegral.Close

/-! The initial phase separation makes the close-encounter set short enough for the strip estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairIntegral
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
open CycleVisit (gain gp)
open FreeDwell (duration duration_pos size)
variable (F : FlowData a T) (i j : Bin n C) {E : ℝ}

def span (C E : ℝ) := duration F * radius F C * E

lemma span_nn (cn : 0 ≤ C) (en : 0 ≤ E) : 0 ≤ span F C E :=
  mul_nonneg (mul_nonneg (duration_pos F).le (radius_nn F cn)) en

lemma close_volume (n₁ : 1 ≤ (n:ℝ)) (cn : 0 ≤ C) (en : 0 ≤ E) (x z : PhasePoint) :
    volume (close F n C E x z) ≤ ENNReal.ofReal (span F C E * (cut n)^2) := by
  by_cases h : sep n E x z
  · have p := zero_lt_one.trans_le n₁
    have h₀ := (LaunchPrice.positive p).2.2.2.1
    have r := radius_nn F cn
    have u : 0 < (n:ℝ)^(-(1/3:ℝ)) := by positivity
    have y : size F 0 x z = dist x z := by
      rw [size,CycleVisit.initial,CycleVisit.initial,dist_eq_norm]
    have v : 0 < dist x z := pos_of_mul_pos_right (u.trans_le h) en
    refine (FreeDwell.visit (I:=close F n C E x z) (p:=radius F C*gap n)
      (CycleLocal.zero_mem F) (v.trans_eq y.symm) (by positivity)
      (fun _ e => ⟨e.1,e.2.2⟩)).trans ?_
    rw [y,span]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ duration F * radius F C * E * (gap n / (n:ℝ)^(-(1/3:ℝ))) := by
        rw [mul_assoc (duration F * radius F C),mul_assoc (duration F) (radius F C),
          mul_div_assoc,mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (duration_pos F).le
        apply mul_le_mul_of_nonneg_left _ r
        rw [←mul_div_assoc,div_le_div_iff₀ v u]
        exact (mul_le_mul_of_nonneg_left h h₀.le).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (too_close n₁).1 (span_nn F cn en)
  have z₀ : close F n C E x z = ∅ := by ext; simp [close,h]
  rw [z₀,measure_empty]
  exact bot_le

lemma close_price (n₁ : 1 ≤ (n:ℝ)) (cp : 1 ≤ C) (en : 0 ≤ E) (fi : fine i)
    (x z : PhasePoint) :
    cost (Icc (-a) T) (strip (close F n C E x z) (raw F i j x z)) ≤
      ENNReal.ofReal (FreeDwell.constant F C*span F C E*pay n) :=
  strip_price F i j n₁ cp fi (close_m ..) (fun _ h => h.1)
    (span_nn F (zero_le_one.trans cp) en)
    (close_volume F n₁ (zero_le_one.trans cp) en x z) x z

end
end CoulombR12.PairIntegral
