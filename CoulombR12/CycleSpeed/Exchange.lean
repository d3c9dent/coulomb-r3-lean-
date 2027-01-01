import CoulombR12.CycleSpeed.Cases

/-! The speed threshold works also for a triangle and for a prescribed extra speed factor. -/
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

lemma Fork.pay (a : Fork c i j k v b₁ b₂ b₃) (u : UnitSpeeds x)
    (w : goal c x i j W₁) (l : x b₁ ≤ x b₂) :
    ratio c x i j ≤ W₁ ∨
      (ratio c x i j * (x v/x b₃)^2 ≤ W₁ ∧ ratio c x j k ≤ x v/x b₃ * W₁) := by
  have pv := u.pos v
  have pa := u.pos b₁
  have pb := u.pos b₂
  have ph := u.pos b₃
  have p := u.pos_prod
  have wp := p.trans_le w.1
  obtain ⟨t,s⟩ := w.2 v a.left a.right
  by_cases n : prod x ≤ W₁*x v*x v^4
  · exact Or.inl (a.simple u n)
  have m := u.triple a.ab a.av a.bv
  right
  suffices h : ratio c x i j * (x v/x b₃)^2 ≤ W₁ by
    rw [a.exchange u]
    exact ⟨h,mul_le_mul_of_nonneg_left h (by positivity)⟩
  rw [ratio,a.first,a.second,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  by_cases triangle : b₂ = b₃
  · subst b₃
    have r : prod x ≤ W₁*x v*x b₂^2 := by
      rcases s with s|⟨e,mem,d⟩
      · refine m.trans ?_
        have y := mul_le_mul_of_nonneg_right l (mul_nonneg pb.le pv.le)
        have z := mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ x v*x b₂^2)
        linarith only [y,z]
      have e₀ : x e ≤ x b₂ := by
        rcases a.sides e mem with rfl|rfl|rfl
        · exact l
        · exact le_rfl
        exact (n d).elim
      exact d.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (u.pos e).le e₀ _).trans
        (pow_le_pow_of_le_one pb.le (u.low _) (by decide))) (by positivity))
    calc
      _ = prod x * prod x^3 * (x v/x b₂)^2 := by rw [←pow_succ']
      _ ≤ (W₁*x v*x b₂^2)*(x b₁*x b₂*x v)^3*(x v/x b₂)^2 := by gcongr
      _ = _ := by field_simp
  have g := u.quad a.ab a.av a.bv a.ah triangle a.vh
  calc
    _ = prod x * prod x^3 * (x v/x b₃)^2 := by rw [← pow_succ']
    _ ≤ (W₁*x v)*(x b₁*x b₂*x v*x b₃)^3*(x v/x b₃)^2 := by gcongr
    _ = W₁*(x b₁*x v*(x b₂*x v))^3*x b₃ := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (u.low _)

end
end CoulombR12.CycleSpeed
