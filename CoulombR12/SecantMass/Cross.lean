import CoulombR12.Mixed.Cross

/-! The cross bound for a pair of common-speed encounters without a time weight. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SecantMass
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat Passages.Mixed
variable {N K s u : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}

/-- The unweighted cross mass in (encounter:cross). There is no
small-window premise, and the piece of the common interval is arbitrary. -/
theorem cross {Q A B C : ℝ} (hn : 0 < N) (hk : 0 ≤ K) (hq : 0 < Q)
    (R : Regular s r) (G : Regular u q) (me : MeasurableSet J)
    (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u)
    (f : Control N Q C A r J) (g : Control N Q C B q J) :
    (∫ t in J, secantKernel K N (r t) (q t)) ≤ 2*K*C*Real.sqrt (A*B) := by
  have a : Icc 0 (min s u) ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_left ..)
  have b : Icc 0 (min s u) ⊆ Icc 0 u := Icc_subset_Icc_right (min_le_right ..)
  have U₁ : Regular (min s u) r := ⟨R.cont.mono a,fun t ht => R.pos t (a ht)⟩
  have V₁ : Regular (min s u) q := ⟨G.cont.mono b,fun t ht => G.pos t (b ht)⟩
  have ki : IntegrableOn (fun t => secantKernel K N (r t) (q t)) J :=
    ((Repeat.continuous hn U₁ V₁ K).integrableOn_compact isCompact_Icc).mono_set
      fun t ht => ⟨(l ht).1,le_min (l ht).2 (m ht).2⟩
  have P := (integrable hn R l 2).const_mul (Real.sqrt (N*Q*B))
  have U := (integrable hn G m 2).const_mul (Real.sqrt (N*Q*A))
  calc
    _ ≤ K * (∫ t in J, (Real.sqrt (N*Q*B) * (N*r t^2)⁻¹ +
        Real.sqrt (N*Q*A) * (N*q t^2)⁻¹)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ki ((P.add U).const_mul _) me ?_
      intro t ht
      have h₁ := R.pos t (l ht)
      have h₂ := G.pos t (m ht)
      calc
        _ = K * ((q t)⁻¹ * (N*r t^2)⁻¹ + (r t)⁻¹ * (N*q t^2)⁻¹) := by
          unfold secantKernel
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (g.sup t ht) (by positivity))
          (mul_le_mul_of_nonneg_right (f.sup t ht) (by positivity))) hk
    _ ≤ K * (Real.sqrt (N*Q*B) * (C * Passages.radius N Q * Real.sqrt A) +
        Real.sqrt (N*Q*A) * (C * Passages.radius N Q * Real.sqrt B)) := by
      rw [integral_add P U,integral_const_mul,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left f.square (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left g.square (Real.sqrt_nonneg _))) hk
    _ = _ := by
      rw [radial_product hn hq f.nonneg,radial_product hn hq g.nonneg,mul_comm B A]
      ring

end
end CoulombR12.SecantMass
