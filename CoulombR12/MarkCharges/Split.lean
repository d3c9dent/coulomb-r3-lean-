import CoulombR12.MarkCharges.Disk

/-! Integrate the actual conditional set at both speeds with the sharp positive-time lower speed threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.MarkCharges
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Orbit Passages Returns Measured
open Passages.Angles (Calibration)
open Initial (ud lag)
variable {n : ℕ} {a σ u Q P R M D C K v : ℝ} {F : FlowData a σ}
    {A : Graph.Settings} {J : Set PhasePoint} {z : PhasePoint}
    {w : Coordinates.Range} {cal : Calibration F.base}
set_option synthInstance.maxSize 8192

theorem split_bound {μ : Measure RoughPin}
    (d₀ : TreeVolume.Control A.Tbar σ C K D μ) (cp : 0 < C)
    (h : ∃ H H' L D, J ⊆ H ∧ Initial.Parent F H H' L D 1 n z)
    (np : 0 < (n:ℝ)) (qp : 0 < Q) (mp : 0 ≤ M) (rp : 0 < R)
    (small : radius n Q ≤ P) {P' : ℝ} (pp : 0 < P')
    (g : (n:ℝ)^(-ud) < Q → Fast F A n Q P') :
    μ (splitLaw F A J n P' R M Q z) ≤
      ENNReal.ofReal D * ENNReal.ofReal (separatePrice F A R M P Q n) := by
  unfold splitLaw separatePrice
  split
  · rw [← cheap A F R Q]
    exact MarkPins.rect (s:=-A.Tbar) (t:=σ) d₀ cp (mul_pos rp qp) (fun _ i => i)
  next big =>
    obtain ⟨_,_,_,_,sub,parent⟩ := h
    have f := g (lt_of_not_ge big)
    exact (MarkPins.sharp d₀ cp (mul_pos rp qp) (MarkPins.cutoffV_pos F qp)
      pp sub parent f.room _).trans (window_cost F np qp mp small)

theorem price_pos (A : Graph.Settings) (n₁ : 1 ≤ (n:ℝ)) (vp : 0 ≤ v) (qp : 0 < Q) :
    0 < Successive.cost A n v Q ∧ radius n Q ≤ Successive.cost A n v Q := by
  have h : 0 < radius n Q := Marks.radius_pos (zero_lt_one.trans_le n₁) qp
  have k := le_mul_of_one_le_right h.le
    (Real.one_le_rpow n₁ (show 0 ≤ 3*Cuts.exponent A+5*v by positivity [Cuts.ep A]))
  exact ⟨h.trans_le k,k⟩

end
end CoulombR12.MarkCharges
