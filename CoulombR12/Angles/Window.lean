import CoulombR12.Angles.Peaks

/-! A strict threshold with the secondary term included in the
margin gives the required physical interval test. -/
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

theorem window_of_margin {k : ℕ} {P : GroupSystem k}
    {params : LocalTestParams} {T Tbar A₀ : ℝ}
    (h : NoStrictPhysicalLocalTests P params T Tbar A₀) (e : LocalEdge P)
    (F : Profile P e.left e.right)
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀) (hN3 : 3 ≤ P.N)
    (hsT : P.t₁ ≤ T) (hq : P.N ^ (-(1 / 3 : ℝ) + params.nu) ≤ e.initialScale)
    (hwidth : F.h ≤ P.N ^ (-params.nu) / 4) :
    let H := P.N ^ (-params.nu)
    let M := (H / 4) / F.h
    let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
    let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
    let tail := (Cinit / K + Csing) * (M ^ 2)⁻¹ +
      (2 / T) * F.K₂ / K * Real.log P.N * (F.p * F.Q)
    P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 + excess F A₀ <
      (1 - tail) * P.totalWeight e.left e.right T A₀ →
    (∑ f ∈ e.neighbors, f.localD ({t | |t - F.tau| ≤ H / 4} ∩ Icc (-Tbar) T)) ≤
      P.N ^ (-10 * params.chi) := by
  dsimp only
  let H := P.N ^ (-params.nu)
  let M := (H / 4) / F.h
  let K := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
  let Cinit := (F.Cq / F.c) ^ 2 * (1 + F.C * F.Cq) ^ 2
  let Csing := F.qFactor * (F.c ^ 3)⁻¹ * ((8 * F.C ^ 3) * F.qFactor)
  let tail := (Cinit / K + Csing) * (M ^ 2)⁻¹ +
    (2 / T) * F.K₂ / K * Real.log P.N * (F.p * F.Q)
  intro hmargin
  have hM : 1 ≤ M := (le_div_iff₀ F.h_pos).2 (by simpa only [one_mul] using hwidth)
  have hMeq : M * F.h = H / 4 := div_mul_cancel₀ _ F.h_pos.ne'
  have ht : (e.omega T Tbar A₀).real {t | H / 4 < |t - F.tau|} ≤
      tail * P.totalWeight e.left e.right T A₀ + excess F A₀ := by
    have ht := F.weightMeasure_tail hT hTbar hA₀ hN3 hsT hM
    change (P.pulseWeightMeasure e.left e.right T Tbar A₀).real
      {t | M * F.h < |t - F.tau|} ≤ tail * P.totalWeight e.left e.right T A₀ + excess F A₀ at ht
    rwa [hMeq] at ht
  have htau : F.tau ∈ Icc 0 T := ⟨F.htau.1, F.htau.2.trans hsT⟩
  refine h.angularWindow_bound hTbar e htau hq ?_
  have hw := P.pulseWeightMeasure_real_univ e.left e.right F.h0 F.hsim F.hsep hT hTbar hA₀ hN3 hsT
  have hmass := e.centralMass_ge_total_sub_tail F.h0 hT hTbar hA₀ hN3 hsT (D := H / 4) (τ := F.tau)
  change (e.omega T Tbar A₀).real univ = P.totalWeight e.left e.right T A₀ at hw
  rw [hw] at hmass
  change _ < (e.omega T Tbar A₀).real ({t | |t - F.tau| ≤ H / 4} ∩ Icc (-Tbar) T)
  change _ < (1 - tail) * P.totalWeight e.left e.right T A₀ at hmargin
  linarith only [ht, hmass, hmargin]

end Angles
end Passages
end
end CoulombR12
