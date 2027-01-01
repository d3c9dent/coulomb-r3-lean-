import CoulombR12.CycleVisit.Visit

/-! A persistent visit pays the square of the enlarged position-speed product. A direct visit uses the original normalized density. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleVisit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag CycleLocal Returns
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleLong (trueTime)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d J E s t p q u v : ℝ} {P : V → PhasePoint}
  {F : FlowData a T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}
  {Z Z' : PhasePoint} {h : Layout D I} {i j : V} {Y : Config I}

def factor (J : ℝ) := 8*(16*J)^3*J
lemma fp (h : 1 ≤ J) : 0 < factor J := by
  have := zero_lt_one.trans_le h
  unfold factor; positivity

lemma lower {f : ℝ → ℝ≥0∞} (up : 0 < u) (vp : 0 < v) (jp : 1 ≤ J)
    (l : ∃ t₀, ∀ t ∈ Icc t₀ (t₀+u/(8*v)),
      f t = ENNReal.ofReal (((16*J*u)^3*(J*v))⁻¹)) :
    1 ≤ ENNReal.ofReal (factor J*(u*v)^2) * ∫⁻ t, f t := by
  have p := zero_lt_one.trans_le jp
  have a := fp jp
  obtain ⟨t,h⟩ := l
  let w := Icc t (t+u/(8*v))
  let y := ((16*J*u)^3*(J*v))⁻¹
  have e : w.indicator (fun _ => ENNReal.ofReal y) ≤ f := by
    intro r
    by_cases m : r ∈ w
    · rw [indicator_of_mem m,h r m]
    rw [indicator_of_notMem m];exact bot_le
  refine le_trans ?_ (mul_le_mul' le_rfl (lintegral_mono e))
  unfold w
  rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,add_sub_cancel_left,
    ← ENNReal.ofReal_mul (show 0 ≤ y by unfold y; positivity),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal]
  exact le_of_eq (by unfold factor y; field_simp)

namespace Meet
variable {l : 2 ≤ D.dist i j} (m : Meet h F i j l Y K s δ J E R p q u v)
include m

lemma small (a : u ≤ δ*R) :
    1 ≤ ENNReal.ofReal (factor J*(δ*R*(q+R))^2) * ∫⁻ t, reading h F i j l Y K δ J u v t := by
  refine (lower m.up m.vp m.jp (m.small_hit a)).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have up := m.up
  have vp := m.vp
  have f := fp m.jp
  have d := m.qscale
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul a d vp.le (up.le.trans a)) _) f.le

lemma big (a : u ≤ p) {N w H : ℝ} {z : ℝ≥0∞}
    (pn : 0 < N) (pw : 0 < w) (ph : 0 ≤ H)
    (pay : z ≤ ENNReal.ofReal (w⁻¹*N⁻¹) * ENNReal.ofReal (H/(p^3*q))) :
    z ≤ ENNReal.ofReal (factor J*H*(w⁻¹*N⁻¹)*((q+R)/q)) *
      reading h F i j l Y K δ J u v s := by
  rw [m.large_hit]
  have jp := zero_lt_one.trans_le m.jp
  have f := fp m.jp
  have qp := m.qp
  have up := m.up
  have vp := m.vp
  have rp := m.rp
  have pp := up.trans_le a
  refine pay.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have b : u^3*v ≤ p^3*(q+R) := by have := m.qscale; gcongr
  have y : ((16*J*u)^3*(J*v)) ≤ factor J * (p^3 * (q+R)) := by
    rw [show (16*J*u)^3*(J*v) = (16*J)^3*J*(u^3*v) by ring]
    exact mul_le_mul (by unfold factor; nlinarith [show 0 ≤ (16*J)^3*J by positivity])
      b (by positivity) f.le
  calc
    _ = factor J*H*(w⁻¹*N⁻¹)*((q+R)/q) * (factor J * (p^3*(q+R)))⁻¹ := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) y |> fun z => by simpa only [one_div] using z) (by positivity)

end Meet

end
end CoulombR12.CycleVisit
