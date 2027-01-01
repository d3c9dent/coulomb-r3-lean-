import CoulombR12.ExteriorDetails.Indices

/-! First-order control of the exact penalty increment. Only the union is required to be connected. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m k R n j l : ℕ}
    {M c B L ε N α η σ δ T C : ℝ} {H D : StampedSubgraph G (Fin m)}
    {F : Finset (Sym2 V)} {w : Sym2 V → ℝ}

/-- Allow disconnected additions, with C fixed before choosing B.
The term ((200C+C²)L)/B is explicit so the choice of B is uniform in n. -/
theorem penalty (hc : 0 < c) (hb : 1 ≤ B) (hl : 0 < L) (hu : 0 ≤ C)
    (big : 200*C+C^2 ≤ ε*B) (H J : StampedSubgraph G (Fin m))
    (n : ℕ) (he : edgeCount J = edgeCount H+n)
    (hs : (edgeCount H:ℝ) ≤ 100*c*L) (hn : (n:ℝ) ≤ 2*c*L)
    (hv : stampVariation H ≤ 100*B) (hj : stampVariation J ≤ stampVariation H+C) :
    (edgeCount J:ℝ) ≤ 102*c*L ∧
    penaltyS c B L J - penaltyS c B L H ≤
      ((2*edgeCount H+n)*n:ℝ)/(c^2*L)+(200*C+C^2)*L/B ∧
    ((2*edgeCount H+n)*n:ℝ)/(c^2*L)+(200*C+C^2)*L/B ≤ 203*(n:ℝ)/c+ε*L := by
  have bp := one_pos.trans_le hb
  have a : stampVariation J ^ 2 - stampVariation H ^ 2 ≤ (200*C+C^2)*B := by
    nlinarith [pow_le_pow_left₀ (stampVariation_nonneg J) hj 2,
      mul_le_mul_of_nonneg_right hv hu, mul_le_mul_of_nonneg_left hb (sq_nonneg C)]
  refine ⟨by rw [he,Nat.cast_add];linarith,?_,?_⟩
  · unfold penaltyS
    rw [he,Nat.cast_add,add_sub_add_comm]
    refine add_le_add (le_of_eq (by ring)) ?_
    rw [←sub_div,div_le_div_iff₀ (by positivity) bp]
    linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ L*B by positivity)]
  · apply add_le_add
    · rw [div_le_div_iff₀ (by positivity) hc]
      have z : 2*(edgeCount H:ℝ)+n ≤ 203*c*L := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right z (show 0 ≤ (n:ℝ)*c by positivity)]
    · rw [div_le_iff₀ bp]
      linarith only [mul_le_mul_of_nonneg_right big hl.le]

theorem added_cost {H : ExteriorStamp G m} (x : SupportSums.Added F w M C H n j D)
    (hc : 0 < c) (hl : 0 < L) (hu : 0 ≤ C) (he : 0 < ε) (hs : (edgeCount H.1:ℝ) ≤ 100*c*L)
    (hn : (n:ℝ) ≤ 2*c*L) :
    ∀ᶠ B : ℝ in atTop, stampVariation H.1 ≤ 100*B →
      penaltyS c B L (graft H.1 D) - penaltyS c B L H.1 ≤
        ((2*edgeCount H.1+n)*n:ℝ)/(c^2*L)+(200*C+C^2)*L/B ∧
      ((2*edgeCount H.1+n)*n:ℝ)/(c^2*L)+(200*C+C^2)*L/B ≤ 203*(n:ℝ)/c+ε*L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((200*C+C^2)/ε)] with B hb u
  intro hv
  exact (penalty hc hb hl hu ((div_le_iff₀' he).mp u) _ _ n x.count hs hn hv x.variation).2

end
end CoulombR12.ExteriorDetails
