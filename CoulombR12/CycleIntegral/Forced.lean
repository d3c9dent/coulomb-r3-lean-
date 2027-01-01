import CoulombR12.CycleIntegral.Parallel

/-! Only one of the two Hilbert–Schmidt squares pays for a single prescribed acceleration. -/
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

lemma due_pos (_c : Circuit V) (_h : Data F C D R D₁ B η K p q G n) (l : 1 ≤ L) :
    toll V C R n η ≤ allowance (inflate V C) R n η L := by
  unfold toll allowance
  gcongr

theorem forced (c : Circuit V) (h : Data F C D R D₁ B η K p q G n)
    (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q) (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|)
    (A₀ : V → Force T) (e : V) (free : ∀ i, i ≠ e → A₀ i = 0)
    (u : (A₀ e).cost ≤ 1) (lp : 1 ≤ L) (m : (A₀ e).cost ≤ L*p (c.after e)) :
    bill c K (orbits F A₀) p q G ≤
      ENNReal.ofReal (mult V (amount V Q D C
        (Real.sqrt (toll V C R n η * allowance (inflate V C) R n η L))) 1) := by
  let L₀ := fun i => if i = e then L else (1:ℝ)
  have z (i) : (A₀ i).cost ≤ 1 := by
    by_cases a : i = e
    · exact a.symm ▸ u
    simp [free i a]
  have d (i) : 1 ≤ L₀ i := by dsimp [L₀]; split <;> first | exact lp | exact le_rfl
  have k (i) : (A₀ i).cost ≤ L₀ i*p (c.after i) := by
    by_cases a : i = e
    · simpa [a,L₀] using m
    simpa [L₀,a,free i a] using (h.pp (c.after i)).le
  have r := due_pos c h lp
  have f := h.fee_pos c
  have v := f.trans_le r
  refine gross c (h.ready c z d k) h.cp qp l (Real.sqrt_pos.mpr (mul_pos f v)) ?_ lo
  intro i j ne
  rw [Real.sq_sqrt (mul_pos f v).le]
  unfold due
  by_cases a : i = e
  · have b : j ≠ e := fun b => ne (b.trans a.symm)
    simp [L₀,a,b,toll,mul_comm]
  by_cases b : j = e
  · simp [L₀,a,b,toll]
  simp only [L₀,ite_eq_right a,ite_eq_right b]
  exact mul_le_mul_of_nonneg_left r f.le

end
end CoulombR12.CycleIntegral
