import CoulombR12.CycleFloor.Mark
import CoulombR12.CycleIntegral.Forced

/-! A single prescribed vertex costs at most the square root of the cubic enlargement. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleForced
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion CycleTrim
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleIntegral (amount mult cut inflate toll localFee)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d U S : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}
open CycleRate (Input Fits window window_m zone zone_m short coin fee_upper coin_upper bound uniform)
variable {B L₀ Z : ℝ} {E : I → Set RoughPin} {e : V}
open CycleIntegral (orbits)
open CycleDensity (maxScale BinFits)
open CycleFloor (valid valid_m openBin)

lemma factor (h : Input F C δ R Q η K n) (w : Circuit V) (_lp : 1 ≤ L₀)
    (zp : 1 ≤ Z) (p : L₀^3 ≤ Z^2) :
    Real.sqrt (toll V C R n η * CycleTime.allowance (inflate V C) R n η L₀) ≤
      toll V C R n η * Z := by
  have cp : 0 < inflate V C := by linarith [CycleIntegral.raised w h.cp]
  have rp := CycleLocal.fee_pos h.rp
  have hn := h.nn
  have tp : 0 < toll V C R n η := by unfold toll CycleTime.allowance;positivity
  have q : CycleTime.allowance (inflate V C) R n η L₀ ≤ toll V C R n η * Z^2 := by
    unfold toll CycleTime.allowance
    rw [one_pow,mul_one,add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ zp))
      (mul_le_mul_of_nonneg_left p (by positivity))
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg tp.le (zero_le_one.trans zp),?_⟩
  exact (mul_le_mul_of_nonneg_left q tp.le).trans_eq (by ring)

lemma scale (h : Input F C δ R Q η K n) (w : Circuit V) (z : 1 ≤ Z)
    (m : x ≤ toll V C R n η * Z) :
    mult V (amount V Q δ C x) 1 ≤
      coin C R Q (Fintype.card V) * ((n:ℝ)^η / δ) * Z := by
  have a : 0 < inflate V C := by linarith [CycleIntegral.raised w h.cp]
  have q := zero_lt_one.trans_le h.qp
  have i : 0 < CycleIntegral.count V := by linarith [CycleIntegral.card w]
  have e := CycleBox.price_pos
  have l : 0 < cut V δ := by unfold cut; positivity [h.dp]
  have t := CycleTime.base_pos (Fintype.card V) l a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coin_upper h w (fee_upper h w).1)
    (zero_le_one.trans z))
  unfold mult amount CycleSpeed.cap
  rw [Real.sqrt_one]
  simp only [mul_one,←mul_assoc]
  rw [mul_assoc _ (toll V C R n η) Z]
  exact mul_le_mul_of_nonneg_left m (by positivity)

structure Limit (H : V → Force T) (B L₀ Z : ℝ) : Prop where
  one : ∃ e, ∀ i, i ≠ e → H i = 0
  small : ∀ i, (H i).cost ≤ 1
  other : ∀ i, (H i).cost ≤ L₀*B
  lp : 1 ≤ L₀
  zp : 1 ≤ Z
  cube : L₀^3 ≤ Z^2

theorem core (h : Input F C δ R Q η K n) (w : Circuit V)
    (f : ∀ i, Fits n Q (p i) (q i)) (b : ∀ i, B ≤ p i) (l : Limit H B L₀ Z) :
    CycleSum.bill w K (orbits F H) p q (zone F C δ p q) ≤
      ENNReal.ofReal (coin C R Q (Fintype.card V)) * ENNReal.ofReal ((n:ℝ)^η / δ) *
        ENNReal.ofReal Z := by
  have pl : CycleIntegral.Plan a T C δ K p q (zone F C δ p q) :=
    ⟨h.cp,h.dp,fun i => (f i).pos,fun i => (f i).vel,h.m,zone_m,
      fun _ t => t.1.1,fun _ t => t.1.2.1⟩
  have lo : ∀ t ∈ zone F C δ p q, ∃ i j, δ ≤ |t i - t j| := fun _ t => t.1.2.2
  have cap : ∀ i, q i ≤ Q := fun i => (f i).cap
  rw [← ENNReal.ofReal_mul' (div_nonneg (zero_le_one.trans h.nn) h.dp.le)]
  by_cases s : short F C δ
  · exact ((CycleIntegral.lag F w H pl h.rp h.vol h.qp cap lo s).trans
      (ENNReal.ofReal_le_ofReal (coin_upper h w (fee_upper h w).2))).trans
      (le_mul_of_one_le_right bot_le (ENNReal.one_le_ofReal.mpr l.zp))
  have data : CycleIntegral.Data F C δ R Q 3 η K p q (zone F C δ p q) n :=
    ⟨pl,h.rp,h.vol,fun i => (f i).high,fun i => (f i).low,h.paid,fun _ t => t.2.resolve_left s⟩
  obtain ⟨e,free⟩ := l.one
  rw [←ENNReal.ofReal_mul' (zero_le_one.trans l.zp)]
  exact (CycleIntegral.forced w data h.qp cap lo H e free (l.small _) l.lp
    ((l.other _).trans (mul_le_mul_of_nonneg_left (b _) (zero_le_one.trans l.lp)))).trans
    (ENNReal.ofReal_le_ofReal (scale h w l.zp (factor h w l.lp l.zp l.cube)))

end
end CoulombR12.CycleForced
