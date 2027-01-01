import CoulombR12.CycleIntegral.Plan

/-! R12 l:lag, allowing common forcing at a vertex and no restrictions on negative test speeds. -/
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

def localFee (V : Type) [Fintype V] (C R : ℝ) := 4*inflate V C*fee R

theorem lag (F : FlowData a T) (c : Circuit V) (A : V → Force T)
    (h : Plan a T C D K p q G) (rp : 0 < R) (v : volume K ≤ ENNReal.ofReal R)
    (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q)
    (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|) (u : C*D ≤ Local.localTime F.toDensity.M) :
    bill c K (orbits F A) p q G ≤
      ENNReal.ofReal (mult V (amount V Q D C (localFee V C R)) 1) := by
  have cp : 0 < inflate V C := by linarith [raised c h.cp]
  have up : 0 < localFee V C R := mul_pos (by positivity) (fee_pos rp)
  apply gross c (J:=fun _ => localFee V C R) _ h.cp qp l up (fun _ _ _ => (sq _).symm.le) lo
  exact h.ready F c A (fun _ => up) fun i =>
    ⟨localDates F,fun t e => ⟨⟨h.date t e _,h.date t e _⟩,(h.span t e _ _).trans u⟩,
      rapid F (A i) h.km cp rp v (h.pp _) (h.qp _) (h.pp _) (h.qp _)⟩

/-- The only dependence on the span in the estimate. The quotient also
covers the triangular case in which the power of D is negative. -/
lemma power (c : Circuit V) (dp : 0 < D) :
    amount V Q D C M = amount V Q 1 C M * D^(Fintype.card V-3) / D := by
  have pp : 0 < count V := by linarith [card c]
  have r : cut V D = cut V 1 * D := by unfold cut; field_simp
  unfold amount CycleSpeed.cap CycleTime.base
  rw [r,←mul_assoc (inflate V C),←mul_assoc (2:ℝ) _ D,mul_pow]
  ring

end
end CoulombR12.CycleIntegral
