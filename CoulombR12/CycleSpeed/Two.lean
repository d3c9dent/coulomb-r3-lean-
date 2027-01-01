import CoulombR12.CycleSpeed.Normalize

/-! Two wide lags suffice for both the basic and the speed-weighted estimates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleSpeed
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum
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

lemma apply_scheme (a : CycleTime.Ready c K Z p q J D C G)
    (h : Limit c q J x D C Y) (cp : 4 ≤ C) (ne : j ≠ i)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (w : 0 ≤ W₁) (u : scheme c x i j W₁) :
    bill c K Z p q G ≤ ENNReal.ofReal (3*(Y*Real.sqrt W₁)) := by
  have yn := h.pos
  have r := h.rate i j ne
  rcases u with u|⟨k,δ,ki,kj,dp,f,g⟩
  · apply CycleSum.plain a ne lo hi (by positivity)
    refine (r.trans (mul_le_mul_of_nonneg_left u (sq_nonneg _))).trans ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt w]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  refine CycleSum.combined a cp ne ki kj dp lo hi (by positivity) ?_ ?_
  · rw [mul_pow Y,Real.sq_sqrt w]
    exact (mul_le_mul_of_nonneg_right r (sq_nonneg δ)).trans
      ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left f (sq_nonneg _)))
  rw [mul_pow Y,Real.sq_sqrt w,mul_left_comm δ]
  exact (h.rate j k kj).trans (mul_le_mul_of_nonneg_left g (sq_nonneg _))

theorem two (a : CycleTime.Ready c K Z p q J D C G)
    (h : Limit c q J x D C Y) (cp : 4 ≤ C) (ne : j ≠ i)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (w : goal c x i j W₁) :
    bill c K Z p q G ≤ ENNReal.ofReal (3*(Y*Real.sqrt W₁)) := by
  have wp := h.speeds.pos_prod.le.trans w.1
  exact (arrange h.speeds ne w).elim (apply_scheme a h cp ne lo hi wp)
    (apply_scheme a h cp ne.symm hi lo wp)

end
end CoulombR12.CycleSpeed
