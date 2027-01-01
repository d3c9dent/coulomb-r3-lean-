import CoulombR12.CycleIntegral.Cycle

/-! A prescribed gap gives the square root of any nonincident speed after the indicated multiplier. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}
variable {Z : V → Motion} {p q J : V → ℝ} {G E : Set (V → ℝ)} {k : V}
  {Y M x₀ y₀ : ℝ}
variable {x : V → ℝ} {e g b₁ b₂ b₃ b₄ : V} {U W₁ Q : ℝ}

lemma scale_root {q g : ℝ} (qp : 0 < q) (gp : 0 < g) (b : 1 ≤ Q) :
    q^2 * Real.sqrt (g/Q/(q/Q)^4) ≤ Q^2 * Real.sqrt g := by
  have h := zero_lt_one.trans_le b
  have r : (q/Q)^4 = ((q/Q)^2)^2 := by ring
  rw [Real.sqrt_div (by positivity),r,Real.sqrt_sq (sq_nonneg _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_self gp.le b)) (sq_nonneg Q))
  field_simp

theorem gain (c : Circuit V) (h : Data F C D R D₁ B η K p q G n)
    (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q) (ei : touches c i e) (gi : ¬touches c i g)
    (gap : ∀ t ∈ G, D ≤ Lag.gap c t i) :
    ENNReal.ofReal (q e ^ 2) * bill c K (orbits F (fun _ => 0)) p q G ≤
      ENNReal.ofReal (mult V (amount V Q D C (toll V C R n η)) 1 * Q^2 * Real.sqrt (q g)) := by
  have f := h.free c
  have b := limit f qp l (h.fee_pos c) (fun _ _ _ => (sq _).symm.le)
  have t : count V * cut V D ≤ D := by
    have m : 1 ≤ count V := by linarith [card c]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ m (by decide : 2 ≠ 0)) f.dp.le).trans_eq
      (cut_id c D)
  have y := prescribed f b (raised c h.cp) ei gi (fun s u => t.trans (gap _ u))
  refine (mul_le_mul' le_rfl y).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let X := amount V Q D C (toll V C R n η)
  have xp : 0 < X := b.pos
  have z := scale_root (h.qp e) (h.qp g) qp
  unfold mult
  rw [Real.sqrt_one,mul_one]
  refine le_trans (b:=count V^2 * (3*X) * (q e^2 * Real.sqrt (q g/Q/(q e/Q)^4))) ?_
    ((mul_le_mul_of_nonneg_left z (by positivity)).trans_eq (mul_assoc ..).symm)
  unfold shrink X amount
  exact le_of_eq (by ring)

end
end CoulombR12.CycleIntegral
