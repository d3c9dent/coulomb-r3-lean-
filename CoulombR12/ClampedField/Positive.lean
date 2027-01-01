import CoulombR12.ClampedField.Both

/-! Set the comparison force to zero at nonpositive times. Only the actual integration interval is used. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ClampedField
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped ContDiff Interval
variable {d D K L a b c t N p Q H σ : ℝ} {x y z u v : R3}

open CoulombR3.Section3.Orbit
namespace Scale
variable (P : Scale) (a₀ : 0 ≤ H) (y : R3) (h : P.small ≤ 1/4)

def B (σ t : ℝ) : R3 → R3 := if 0 < t then P.aroundPin a₀ y h σ t else 0

lemma clip_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : a ≤ 0) (hb : 0 ≤ b) (J : ℝ → (R3 → R3) → E) (zero : ∀ t, J t 0 = 0) :
    (∫ t in a..b, J t (P.B a₀ y h σ t)) = ∫ t in (0:ℝ)..b, J t (P.aroundPin a₀ y h σ t) := by
  have eq : (fun t => J t (P.B a₀ y h σ t)) =
      (Ioi (0:ℝ)).indicator (fun t => J t (P.aroundPin a₀ y h σ t)) := by
    funext t
    by_cases g : 0 < t
    · simp [B,Set.indicator_of_mem,g]
    simp [B,g,zero]
  have same : Ioc a b ∩ Ioi 0 = Ioc 0 b := by
    ext s
    exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨ha.trans_lt z.1,z.2⟩,z.1⟩⟩
  rw [eq,intervalIntegral.integral_of_le (ha.trans hb),intervalIntegral.integral_of_le hb,
    setIntegral_indicator measurableSet_Ioi,same]

def change (σ t : ℝ) (u : R3) := ∫ s in σ..t, P.B a₀ y h σ s u

lemma change_eq (hs : 0 ≤ σ) (t : ℝ) (u : R3) :
    P.change a₀ y h σ t u = P.rate a₀ y h σ (max t 0) u := by
  rcases le_total t 0 with g|g
  · rw [change,max_eq_right g,rate,intervalIntegral.integral_symm,
      P.clip_integral a₀ y h (σ:=σ) g hs (fun _ f => f u) (fun _ => rfl),
      intervalIntegral.integral_symm (a:=σ),neg_neg]
  rw [change,max_eq_left g,rate]
  apply intervalIntegral.integral_congr_uIoo
  intro s e
  have k : 0 < s := (le_min hs g).trans_lt e.1
  simp [B,k]

end Scale

end
end CoulombR12.ClampedField
