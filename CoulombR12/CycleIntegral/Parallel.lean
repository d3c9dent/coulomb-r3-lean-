import CoulombR12.CycleIntegral.Gain

/-! Two parallel tests of fixed separation, with both initial phases retained. -/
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

def parallelTests (P : Density T) (K : Set PhasePoint) (p q r u : ℝ)
    (t : Dates) (z : Twin) :=
  let U := orbit P 0
  (K ×ˢ K).indicator (fun y =>
    Spread.atom 1 p q (U t.1 y.1-U t.1 y.2) *
    Spread.atom 1 r u (U t.2 y.1-U t.2 y.2)) z

theorem parallel {p q : ℝ} (P : Density T) (w : CycleLong.Price P K a d D B η n)
    (pp : 0 < p) (l : p ≤ D) (qp : 0 < q) (rp : 0 < r)
    (k : (n:ℝ)^(-B) ≤ r) (up : 0 < u) :
    (∫⁻ t in far a T d p q r u, ∫⁻ z, parallelTests P K p q r u t z) ≤
      ENNReal.ofReal (price^2 * (n:ℝ)^η/(q*u)) := by
  let c := ENNReal.ofReal (price*q^2) * ENNReal.ofReal (price*u^2)
  have f : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine le_trans (b:= c * ∫⁻ t in far a T d p q r u, energy K (orbit P 0) p q r u t) ?_
    ((mul_le_mul' le_rfl (CycleLong.free w pp l qp k up)).trans_eq ?_)
  · rw [←lintegral_const_mul' _ _ f]
    apply lintegral_mono
    intro t
    dsimp only [energy,overlapCost]
    rw [←lintegral_const_mul' _ _ f,Measure.volume_eq_prod]
    apply lintegral_mono
    intro z
    dsimp only [parallelTests]
    by_cases h : z ∈ K ×ˢ K
    · rw [indicator_of_mem h]
      refine (mul_le_mul' (individual (F:=orbit P 0 t.1) (G:=orbit P 0 t.1) pp qp h.1 h.2)
        (individual (F:=orbit P 0 t.2) (G:=orbit P 0 t.2) rp up h.1 h.2)).trans_eq ?_
      exact mul_mul_mul_comm ..
    rw [indicator_of_notMem h]
    exact bot_le
  have := price_pos
  unfold c
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply congrArg _
  field_simp


end
end CoulombR12.CycleIntegral
