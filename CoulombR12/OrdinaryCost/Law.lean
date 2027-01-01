import CoulombR12.OrdinaryCost.Motion

/-! An ordinary edge has no marking multiplier. Its joint two-visit price is bounded on any prescribed dyadic shell. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OrdinaryCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (out start pre free scale rate)
open Passages Passages.Angles
variable {a T N Q p R C M u r s η c A : ℝ}
    {w : Coordinates.Range} {B : VlasovBackground} {cal : Calibration B}
    {n : ℕ} {x : RoughPin}
open PinDensity (transport duration duration_meas scaleP scale_pos Light Reading growth)
open Returns (Threshold returnCondition Weights Buffered)
open MarkPins (enlarged)
open Marks (wide)
variable {W : Weights} {F : FlowData a T} {S : Threshold W (Initial.law F.extended)}
    {G : Graph.Settings} {q τ ξ ρ δ h : ℝ} {J : Set PhasePoint}

open Coordinates.Range (Branch)
open TreeVolume (Ed infR spanR boundsR)
open Volume (tagged paired laws)
variable {H : Full n} {br : Branch H} {L : Volume.Shell br} {j : Ed br} {v : ℝ}
    {J : Set (Sym2 (Fin n))}
    {Y : Set (PhasePoint × RoughPin)} {b : ℝ≥0∞}
    {J₁ : Set PhasePoint} (nn : 3 ≤ (n:ℝ)) (fl : 1 ≤ G.A * Real.log n)
    (off : ¬tagged J br j) (f : j.val ∈ br.order.forest.edgeSet) (out : ¬paired br j)
    (l : Light w cal G τ n) (qp : 0 < q) (hp : 0 < h)

lemma factor (G : Graph.Settings) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ G.A * Real.log n := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (1 / G.A))] with n h
  rw [mul_comm]
  exact (div_le_iff₀ G.ap).mp h

def density (w : Coordinates.Range) (cal : Calibration B) (G : Graph.Settings)
    (N p q : ℝ) :=
  ENNReal.ofReal (8*cal.Cq*growth G.Tbar B.T (infR B w.β) (spanR B w.β) *
       Real.log N ^ 2 / (p^3*q))

include nn fl l f off out qp in
lemma joint (pp : 0 < p)
    (mins : ∀ y ∈ Y, p / 2 ≤ ‖(pre y.2).2.1‖ ∧ q/cal.Cq ≤ scale n (pre y.2).2) :
    (volume.prod (laws w cal G v L J j)) Y ≤ density w cal G n p q * volume Y := by
  have d := PinDensity.ordinary (v:=v) (L:=L) (J:=J) (G:=G) (Y:=Y) w cal nn l.1 pp qp
    (zero_lt_one.trans_le cal.cq) f out mins
  rw [ite_eq_right off,one_mul] at d
  exact d.trans (mul_le_mul_left (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
    (inv_le_one_of_one_le₀ fl))) _)

include nn fl f off out qp hp in
theorem ordinary {cal : Calibration F.base}
    (cap : Capacity F J₁ G.Tbar C M τ n) (light : Light w cal G τ n)
    (rp : 0 ≤ ρ) (pu : wide n ρ q ≤ (n:ℝ)^(-τ))
    (read : ∀ y ∈ Y, Reading F cal G C M τ ξ ρ J₁ n q h y) :
    (volume.prod (laws w cal G v L J j)) Y ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+5*τ)/q) := by
  rcases Y.eq_empty_or_nonempty with e|⟨x,i⟩
  · rw [e,measure_empty];exact bot_le
  have np : 0 < (n:ℝ) := by linarith
  have e := read _ i
  have pp := scale_pos np qp hp
  have d := joint (v:=v) (L:=L) (Y:=Y) nn fl off f out light qp pp
    (fun y m => ⟨(read y m).min,(read y m).speed⟩)
  have pl : (n:ℝ)^(-(1:ℝ)) ≤ wide n ρ q := by
    apply le_trans _ (Marks.split np qp e.top)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have r := motion (Y:=Y) cap (by linarith) qp pp pl pu (fun y m => (read y m).cost)
  exact (d.trans (mul_le_mul_right r _)).trans (PinDensity.density_price np qp pp light)

end
end CoulombR12.OrdinaryCost
