import CoulombR12.CycleSpeed.Arrange

/-! Normalize speeds while retaining only the product budget for two distinct transitions. -/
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

def cap (m : ℕ) (Q D C M : ℝ) :=
  CycleBox.price^m * (Q^m)^2 * (CycleTime.base m D C*C*M)

lemma cap_pos (m : ℕ) (qp : 1 ≤ Q) (cp : 0 < C) (dp : 0 < D) (mp : 0 < M) :
    0 < cap m Q D C M := by
  have := price_pos
  have b := base_pos m dp cp
  have v := zero_lt_one.trans_le qp
  unfold cap
  positivity

structure Limit (c : Circuit V) (q J x : V → ℝ) (D C Y : ℝ) : Prop where
  speeds : UnitSpeeds x
  pos : 0 < Y
  rate : ∀ i j : V, j ≠ i → CycleSum.rate c q J D C i j ≤ Y^2 * ratio c x i j

def shrink (q : V → ℝ) (Q : ℝ) (b : V) := q b / Q

lemma limit (a : CycleTime.Ready c K Z p q J D C G)
    (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q) (mp : 0 < M)
    (joint : ∀ i j, j ≠ i → J i * J j ≤ M^2) :
    Limit c q J (shrink q Q) D C (cap (Fintype.card V) Q D C M) := by
  have q₀ := zero_lt_one.trans_le qp
  have cp : 0 < C := by linarith [a.cp]
  have b := base_pos (Fintype.card V) a.dp cp
  let x := shrink q Q
  have u : UnitSpeeds x := ⟨fun i => div_pos (a.qp i) q₀,
    fun i => (div_le_one q₀).mpr (l i)⟩
  refine ⟨u,cap_pos _ qp cp a.dp mp,?_⟩
  intro i j ne
  have ps (i : V) : 0 < speed c x i := mul_pos (u.pos _) (u.pos _)
  have g (i : V) : speed c x i ≤ speed c q i :=
    mul_le_mul (div_le_self (a.qp i).le qp) (div_le_self (a.qp _).le qp)
      (u.pos _).le (a.qp _).le
  have d : CycleSum.total q = price^Fintype.card V * ((Q^Fintype.card V)^2 * prod x^2) := by
    have e : q = fun i => Q * x i := by
      funext i; exact (mul_div_cancel₀ _ q₀.ne').symm
    conv_lhs => unfold CycleSum.total;rw [e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,mul_pow]
    rfl
  have pi' := ps i
  have pj' := ps j
  have pi := pi'.trans_le (g i)
  have pj := pj'.trans_le (g j)
  have p₀ := u.pos_prod
  have u₀ := price_pos
  have u₁ := a.jp i
  have u₂ := a.jp j
  calc
    _ = (price^Fintype.card V * (Q^Fintype.card V)^2 *
        (CycleTime.base (Fintype.card V) D C*C))^2 * (J i * J j) *
        (prod x ^ 4 / (speed c q i*speed c q j)^3) := by
      rw [CycleSum.rate,d,CycleTime.size,CycleTime.size]
      field_simp

    _ ≤ (price^Fintype.card V * (Q^Fintype.card V)^2 *
        (CycleTime.base (Fintype.card V) D C*C))^2 * M^2 *
        (prod x ^ 4 / (speed c x i*speed c x j)^3) := by
      have t := joint i j ne
      gcongr <;> exact g _
    _ = _ := by unfold cap ratio;rw [← mul_pow];simp only [x,mul_assoc]

end
end CoulombR12.CycleSpeed
