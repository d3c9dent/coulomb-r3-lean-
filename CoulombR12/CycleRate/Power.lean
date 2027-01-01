import CoulombR12.CycleRate.Zone

/-! Keep the sole inverse span explicitly, including the triangular circuit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleRate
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

def coin (C R Q : ℝ) (m : ℕ) :=
  (m:ℝ)^2 * (3 * CycleSpeed.cap m Q (1/(m:ℝ)^2) (C*(m:ℝ)^2)
    (4*(C*(m:ℝ)^2)*CycleLocal.fee R+4))

lemma coin_eq : coin C R Q (Fintype.card V) =
    mult V (amount V Q 1 C (localFee V C R + 4)) 1 := by
  simp [coin,mult,amount,cut,inflate,localFee,CycleIntegral.count]

lemma fee_upper (h : Input F C δ R Q η K n) (w : Circuit V) :
    toll V C R n η ≤ (localFee V C R + 4) * (n:ℝ)^η ∧
      localFee V C R ≤ (localFee V C R + 4) * (n:ℝ)^η := by
  have a : 0 < inflate V C := by linarith [CycleIntegral.raised w h.cp]
  have p : 0 < localFee V C R := mul_pos (by positivity) (CycleLocal.fee_pos h.rp)
  have v : toll V C R n η = localFee V C R + 4*(n:ℝ)^η := by
    unfold toll localFee CycleTime.allowance
    ring
  rw [v]
  constructor <;> nlinarith [h.nn]

lemma coin_upper (h : Input F C δ R Q η K n) (w : Circuit V)
    (y : x ≤ (localFee V C R + 4) * (n:ℝ)^η) :
    mult V (amount V Q δ C x) 1 ≤ coin C R Q (Fintype.card V) * ((n:ℝ)^η / δ) := by
  have a : 0 < inflate V C := by linarith [CycleIntegral.raised w h.cp]
  have p : 0 < localFee V C R := mul_pos (by positivity) (CycleLocal.fee_pos h.rp)
  have q := zero_lt_one.trans_le h.qp
  have i : 0 < CycleIntegral.count V := by linarith [CycleIntegral.card w]
  have e := CycleBox.price_pos
  have l : 0 < cut V 1 := by unfold cut; positivity
  have f := CycleTime.base_pos (Fintype.card V) l a
  have pos := h.dp
  rw [coin_eq,CycleIntegral.power w pos]
  have b : x * δ^(Fintype.card V-3) ≤ (localFee V C R+4)*(n:ℝ)^η :=
    (mul_le_mul_of_nonneg_right y (pow_nonneg pos.le _)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ pos.le h.ds))
  unfold mult amount CycleSpeed.cap
  rw [Real.sqrt_one]
  let g := CycleIntegral.count V^2 * 3 *
    (CycleBox.price^Fintype.card V * (Q^Fintype.card V)^2 *
      (CycleTime.base (Fintype.card V) (cut V 1) (inflate V C)*inflate V C))
  have gp : 0 ≤ g := by unfold g; positivity
  refine le_trans (b:=g * (x*δ^(Fintype.card V-3)) / δ) (le_of_eq (by unfold g; ring)) ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b gp) pos.le).trans_eq (by unfold g; ring)

end
end CoulombR12.CycleRate
