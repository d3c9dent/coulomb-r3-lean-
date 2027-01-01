import CoulombR12.Angles.Window
import CoulombR12.Angles.Margin

/-! Use half of the central lower bound in the old mass margin,
leaving room for the secondary contribution. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
namespace Angles
open Profile
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {T Tbar A₀ C c Cq L Θ R ℓ N Q ν χ U V : ℝ}


theorem local_window {T Tbar A₀ c C Cq : ℝ}
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA : 0 < A₀)
    (hc : 0 < c) (hC : 0 < C) (hCq : 1 ≤ Cq) (up : 0 < U) (vp : 0 < V) (params : LocalTestParams) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P)
      (F : Profile P e.left e.right),
      N₀ ≤ P.N → 3 ≤ P.N → P.t₁ ≤ T →
      F.c = c → F.C = C → F.Cq = Cq → F.Q = e.initialScale →
      F.K₂ = U → F.K₃ = V → Guard F params.nu →
      NoStrictPhysicalLocalTests P params T Tbar A₀ →
      P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale →
      P.N ^ (-params.chi) ≤ pulseTheta P.N F.p F.Q →
      (∑ f ∈ e.neighbors, f.localD ({t | |t - F.tau| ≤ P.N ^ (-params.nu) / 4} ∩
        Icc (-Tbar) T)) ≤ P.N ^ (-10 * params.chi) := by
  let qf := Cq * (1 + Real.log Cq) ^ 2
  let K := min ((4 * C ^ 2 * Cq ^ 2)⁻¹) (((8 * C ^ 3) * qf)⁻¹)
  let Ct := (Cq / c) ^ 2 * (1 + C * Cq) ^ 2 / K + qf * (c ^ 3)⁻¹ * ((8 * C ^ 3) * qf)
  let Ca := (2 / T) * U / K
  have hCq' : 0 < Cq := zero_lt_one.trans_le hCq
  have hqf : 0 < qf := by dsimp [qf]; positivity [Real.log_nonneg hCq]
  have hK : 0 < K := lt_min (by positivity) (by positivity)
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  have hCa : 0 ≤ Ca := by dsimp only [Ca]; positivity
  have hχ := params.chi_pos
  have hχν : params.chi < params.nu := by unfold LocalTestParams.chi; linarith [params.hnu_pos]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((small params hA hCq vp).and
      (localAngular_mass_margin params.hnu_pos hχ hχν hA (half_pos hK) hCt hCa))
  refine ⟨N₀, ?_⟩
  intro k P e F hlarge hN3 hs hFc hFC hFq hFQ hu hv g htest hfast hangle
  have hqf_eq : F.qFactor = qf := by unfold Profile.qFactor qf; rw [hFq]
  have hw := F.totalWeight_lower hT hA hN3 hs
  rw [hFC, hFq, hqf_eq] at hw
  have hw' : (A₀ * Real.log P.N)⁻¹ * (K * pulseAmp P.N F.p F.Q) ≤
      P.totalWeight e.left e.right T A₀ := hw
  let w := P.totalWeight e.left e.right T A₀
  have wh : (A₀ * Real.log P.N)⁻¹ * (K/2 * pulseAmp P.N F.p F.Q) ≤ w/2 := by
    exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right hw' (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨err,hh⟩ := hN₀ P.N hlarge
  have fast : P.N ^ (-(1/3:ℝ)+params.nu) ≤ F.Q := hFQ.symm ▸ hfast
  obtain ⟨hwidth, hmargin⟩ := hh F.p F.Q (w/2) F.p_pos F.hQ fast hangle wh
  have a : P.N ^ (-(3*params.chi)) ≤ pulseTheta P.N F.p F.Q :=
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ P.N by linarith) (by linarith : -(3*params.chi) ≤
      -params.chi)).trans hangle
  have x := err F rfl hFq hv fast a g
  apply window_of_margin htest e F hT hTbar hA hN3 hs hfast hwidth
  rw [hFc, hFC, hFq, hqf_eq, hu, ← hFQ]
  let M := (P.N ^ (-params.nu)/4) / F.h
  let t := Ct * (M ^ 2)⁻¹ + Ca * Real.log P.N * (F.p * F.Q)
  have hpos : 0 < P.N ^ (1-4*params.chi)*F.Q^2 := by positivity [P.hN,F.hQ]
  change _ < (1-t)*(w/2) at hmargin
  change _ < (1-t)*w
  linarith only [x,hmargin,hpos]

end Angles
end Passages
end
end CoulombR12
