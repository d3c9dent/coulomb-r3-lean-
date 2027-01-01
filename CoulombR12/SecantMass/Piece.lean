import CoulombR12.SecantMass.Factor

/-! Hölder with two different physical prefixes, including zero mass. -/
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

/-- The use of absolutes is local to the extension outside J.
No sign is required of either distance beyond its own prefix. -/
theorem piece (hn : 0 < N) (R : Regular s r) (G : Regular u q)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u) :
    (∫ t in J, (N*r t^2*q t)⁻¹) ≤
      mass N r J ^ (2/3:ℝ) * mass N q J ^ (1/3:ℝ) := by
  let w (f : ℝ → ℝ) (t : ℝ) := |(N*f t^3)⁻¹|
  have pos (f : ℝ → ℝ) (t : ℝ) : 0 ≤ w f t := abs_nonneg _
  have vals (f : ℝ → ℝ) (t : ℝ) (h : 0 < f t) :
      w f t = (N*f t^3)⁻¹ := abs_of_pos (by positivity)
  have eq (f : ℝ → ℝ) (h : ∀ t ∈ J, 0 < f t) :
      ∫ t in J, w f t = mass N f J :=
    setIntegral_congr_fun me fun t ht => vals f t (h t ht)
  have ex : (fun t => w r t ^ (2/3:ℝ) * w q t ^ (1/3:ℝ)) =ᵐ[volume.restrict J]
      fun t => (N*r t^2*q t)⁻¹ := by
    filter_upwards [ae_restrict_mem me] with t ht
    have x := R.pos t (l ht)
    have y := G.pos t (m ht)
    rw [vals r t x,vals q t y]
    exact factor hn x y
  rw [← integral_congr_ae ex,← eq r (fun t ht => R.pos t (l ht)),
    ← eq q (fun t ht => G.pos t (m ht))]
  exact holder_two_thirds_one_third (f := w r) (g := w q)
    (Passages.Mixed.integrable hn R l 3).abs (Passages.Mixed.integrable hn G m 3).abs
    (pos r) (pos q) (Integrable.congr (piece_int hn R G l m) ex.symm)

end
end CoulombR12.SecantMass
