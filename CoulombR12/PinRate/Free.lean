import CoulombR12.PinRate.Dimensions

/-! Spatial and velocity prices for ordinary pins with subpower constants uniform in both dyads. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (pre free bridge bridgeScale bridgeReach spanR infR boundsR)
open RelativeDate (width scale)
open KeplerVolume (Sample)
open Coordinates.Range (Branch)
open Volume (paired tagged laws)
open FirstEquality (power power_plus power_le)
attribute [local irreducible] Density.move
variable {n : ℕ} {N T a c R p q Q v τ C d L M : ℝ} {z : PhasePoint} {u : RoughPin}
    {B : VlasovBackground} {F : FlowData a T} {A : Graph.Settings}
    {w : Coordinates.Range} {cal : Calibration B} {H : Full n}
    {br : Branch H} {j : TreeVolume.Ed br} {J : Set (Sym2 (Fin n))}
    {sh : Volume.Shell br} {Y : Set Sample} {K : ℝ≥0∞}
    {W : Returns.Weights} {S : Returns.Threshold W (Initial.law F.extended)}
    {U : Returns.Force T} {o : Bool}

def rate (a T c R : ℝ) := 16*R^4*PinDensity.growth a T c R

lemma free_cost (nn : 3 ≤ N) (hc : 0 < c) (hr : 1 ≤ R) (ht : 0 < T)
    (ha : 0 < a) (hs : c/N ≤ 1) (lo : (N^2)⁻¹ ≤ c/N) (lg : 1 ≤ M*Real.log N)
    (l : -1 ≤ u.1) (pp : 0 < p) (qp : 0 < Q)
    (sp : p/2 ≤ width N u) (sq : Q/2 ≤ scale N u) :
    free N c R a T M u ≤ ENNReal.ofReal (rate a T c R * Real.log N ^ 2 / (p^3*Q)) := by
  by_cases e : free N c R a T M u = 0
  · rw [e];exact bot_le
  obtain ⟨s,h⟩ := free_point nn lo hr l e
  have r := zero_lt_one.trans_le hr
  have m : p/R/2 ≤ ‖(pre u).2.1‖ := by
    rw [div_right_comm]
    exact (div_le_iff₀' r).mpr (sp.trans s)
  have v : Q/(2*R) ≤ TreeVolume.scale N (pre u).2 :=
    (div_le_iff₀' (by positivity)).mpr (by linarith)
  have b := PinDensity.point (A:=M) nn hc hr ht ha hs (div_pos pp r) qp
    (mul_pos two_pos r) m v
  refine b.trans ((mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
    (inv_le_one_of_one_le₀ lg))).trans_eq ?_)
  congr 1
  unfold rate
  field_simp
  ring

structure Light (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (N τ : ℝ) : Prop where
  nn : 3 ≤ N
  lg : 1 ≤ Real.log N
  fac : 1 ≤ A.A * Real.log N
  le : infR B w.β / N ≤ 1
  tiny : (N^2)⁻¹ ≤ infR B w.β / N
  free : rate A.Tbar B.T (infR B w.β) (spanR B w.β) * Real.log N^2 ≤ N^τ
  bridge : 256*(spanR B w.β+4) ≤ N^τ

lemma light (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (tp : 0 < τ) : ∀ᶠ N : ℝ in atTop, Light w B A N τ := by
  have i := boundsR B w.β
  have h := PinDensity.growth_pos A.tp B.hT i.1 (infR B w.β)
  have r := zero_lt_one.trans_le i.1
  have e : 0 ≤ rate A.Tbar B.T (infR B w.β) (spanR B w.β) := by unfold rate;positivity
  filter_upwards [eventually_ge_atTop 3,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/A.A)),eventually_ge_atTop (infR B w.β),
    eventually_ge_atTop (1/infR B w.β),PinMoment.log_budget tp e 2,
    (tendsto_rpow_atTop tp).eventually (eventually_ge_atTop (256*(spanR B w.β+4)))]
    with N nn a b c d g f
  have np : 0 < N := by linarith
  refine ⟨nn,a,(div_le_iff₀' A.ap).mp b,(div_le_one np).mpr c,?_,by simpa using g,f⟩
  rw [one_div] at d
  have x := inv_anti₀ (inv_pos.mpr i.2) d
  rw [inv_inv] at x
  rw [pow_two,mul_inv,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right x np.le

end
end CoulombR12.PinRate
