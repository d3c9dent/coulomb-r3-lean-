import CoulombR12.Angles.Interval
import CoulombR12.Fan.Scales
import CoulombR12.Angles.Edges

/-! Expose the deflection lower bound in eq:intervalweight using the total-weight inequality as in Angles.Interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExactScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open Fan
variable {N x y a b c p q r s d h u j α δ : ℝ}

open Passages Passages.Angles Passages.Profile
variable {U V : ℝ}

theorem intervalheight {T Tbar A₀ R c Cq : ℝ}
    (hT : 0 < T) (hTbar : 0 < Tbar) (hA₀ : 0 < A₀) (hR : 0 < R)
    (hc : 0 < c) (hCq : 1 ≤ Cq) (up : 0 < U) (vp : 0 < V) (params : LocalTestParams) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P)
      (F : Profile P e.left e.right),
      N₀ ≤ P.N → 3 ≤ P.N → P.t₁ ≤ T →
      F.c = c → F.Cq = Cq → F.Q = e.initialScale → F.p ≤ R →
      F.K₂ = U → F.K₃ = V →
      ∀ {a b : ℝ}, P.N ^ (1 - 4 * params.chi) * e.initialScale ^ 2 ≤
        (e.omega T Tbar A₀).real (Icc a b) →
      P.N ^ (-(3 * params.chi)) ≤ angle e := by
  let qf := Cq * (1 + Real.log Cq) ^ 2
  let W := ((Cq / c) ^ 2 + (2 / T) * U * R +
    qf * V * (2 + Real.log Cq) ^ 2) / A₀
  have hCq' := zero_lt_one.trans_le hCq
  have hqf : 0 < qf := by dsimp [qf]; positivity [Real.log_nonneg hCq]
  have hW : 0 < W := by dsimp [W]; positivity
  have hχ := params.chi_pos
  have hlog := eventually_log_lt_power hχ hW
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hlog
  refine ⟨N₀, ?_⟩
  intro k P e F hlarge hN3 hsT hFc hFq hFQ hpR hU hV a b hmass
  have hlog := hN₀ P.N hlarge
  let n := P.N
  let θ := pulseTheta P.N F.p F.Q
  let w := P.totalWeight e.left e.right T A₀
  have hn : 0 < n := P.hN
  have hn1 : 1 ≤ n := by dsimp [n]; linarith
  have hqf_eq : F.qFactor = qf := by unfold Profile.qFactor qf; rw [hFq]
  have hw_eq : (e.omega T Tbar A₀).real univ = w :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep hT hTbar hA₀ hN3 hsT
  let : IsFiniteMeasure (e.omega T Tbar A₀) :=
    ⟨lt_top_iff_ne_top.2 (e.omega_finite F.h0 hT hN3)⟩
  have hmass' : n ^ (1 - 4 * params.chi) * F.Q ^ 2 ≤ w := by
    rw [hFQ, ← hw_eq]
    exact hmass.trans (measureReal_mono (subset_univ _))
  have hθp : 0 < θ := by dsimp [θ, pulseTheta]; positivity [F.hQ, F.p_pos, P.hN]
  have hWscale : F.Wscale = n * F.Q ^ 2 * θ ^ 2 := by
    unfold Profile.Wscale pulseAmp θ pulseTheta n
    field_simp [P.hN.ne', F.p_pos.ne', F.hQ.ne']
  have hw : w ≤ W * Real.log n * (n * F.Q ^ 2 * θ ^ 2) := by
    have hw := F.totalWeight_upper hT hA₀ hN3 hsT hpR
    rw [hFc, hFq, hqf_eq, hWscale,hU,hV] at hw
    convert hw using 1
    dsimp [W, n]
    ring
  have hθl : n ^ (-(3 * params.chi)) ≤ θ := by
    by_contra! hlt
    have hlog' : W * Real.log n ≤ n ^ params.chi := hlog.le
    have hnum : n ^ (1 - 4 * params.chi) ≤ W * Real.log n * (n * θ ^ 2) := by
      have hh := hmass'.trans hw
      have hEq : W * Real.log n * (n * F.Q ^ 2 * θ ^ 2) =
          (W * Real.log n * (n * θ ^ 2)) * F.Q ^ 2 := by ring
      rw [hEq] at hh
      exact le_of_mul_le_mul_right hh (sq_pos_of_pos F.hQ)
    have hs := pow_lt_pow_left₀ hlt hθp.le (by norm_num : 2 ≠ 0)
    have hsm : W * Real.log n * (n * θ ^ 2) < n ^ (1 - 4 * params.chi) := by
      refine ((mul_le_mul_of_nonneg_right hlog' (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs hn)
          (Real.rpow_pos_of_pos hn _))).trans_le ?_
      have he : n ^ params.chi * (n * (n ^ (-(3 * params.chi))) ^ 2) =
          n ^ (1 - 5 * params.chi) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
        nth_rw 2 [← Real.rpow_one n]
        rw [← Real.rpow_add hn, ← Real.rpow_add hn]
        congr 1
        norm_num
        ring
      rw [he]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact (not_lt_of_ge hnum) hsm
  rw [←theta_eq F hFQ]
  exact hθl

end
end CoulombR12.ExactScales
