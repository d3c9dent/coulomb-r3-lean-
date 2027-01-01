import CoulombR12.WeakDetails.Price
import CoulombR12.Inflate.Reference
import CoulombR12.Inflate.Changed

/-! Each admissible shell is covered before taking the supremum over histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WeakDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 Passages CoulombR3.Section3 Section2.Particles Inflate
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {f : R3 → ℝ}

theorem shell_bound (hp : 0 < N) (qp : 0 < q) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R)
    {g : RoughPin → ℝ} (m : Measurable g) (h : Sections a T K g)
    (ν : Measure R3) [IsProbabilityMeasure ν] (t : ℝ) (v : t ∈ Icc (-a) T) :
    (∫⁻ z, test C (q+tolerance N) (cap N q) (g (t,z)) ∂ν.prod (roughPinVelocityLaw R)) ≤
      ENNReal.ofReal (coefficient K C * price N q) := by
  let _ : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total rp).trans_lt ENNReal.ofReal_lt_top⟩
  have mg : Measurable fun z => test C (q+tolerance N) (cap N q) (g (t,z)) :=
    ((test_meas ..).comp m).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ mg.aemeasurable]
  refine (lintegral_mono (g:=fun _ => ENNReal.ofReal (coefficient K C * price N q)) ?_).trans_eq
    (by rw [lintegral_const,measure_univ,mul_one])
  intro x
  exact test_bound kp cp (h t v x)
    (m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) R
    (add_pos qp (tol_pos hp)) (cap_pos hp qp).le

lemma shell_hit (s : Graph.Setup P) (t : 0 ≤ P.t₁)
    (B : VlasovBackground) (u : Graph.Settings) (e : LocalEdge P)
    (hs : q/2 < e.initialScale) (hh : e.initialScale ≤ q)
    (c : 0 ≤ C) (close : d ≤ C*(e.initialScale+tolerance P.N)) :
    (ENNReal.ofReal (Graph.ratio B u e P.t₁))^(5/4:ℝ) ≤
      test C (q+tolerance P.N) (cap P.N q) d := by
  obtain ⟨a,b⟩ := ratio_bounds s t B u e
  have l := s.pos e
  have p := l.trans_le hh
  have m := tol_pos P.hN
  have y : e.initialScale⁻¹ ≤ 2/q := by
    rw [inv_eq_one_div,div_le_div_iff₀ l p]
    linarith
  rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans a) (by norm_num : (0:ℝ) ≤ 5/4)]
  apply test_hit _ (zero_le_one.trans a) (b.trans (min_le_min le_rfl y))
  exact close.trans (by nlinarith [mul_le_mul_of_nonneg_left hh c])

end
end CoulombR12.WeakDetails
