import CoulombR12.CycleSum.Combined

/-! Normalize the speeds once. The product is bounded by the product on any subset. -/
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

def prod (x : V → ℝ) := ∏ i, x i

structure UnitSpeeds (x : V → ℝ) : Prop where
  pos : ∀ i, 0 < x i
  low : ∀ i, x i ≤ 1

lemma UnitSpeeds.pos_prod (a : UnitSpeeds x) : 0 < prod x := Finset.prod_pos fun i _ => a.pos i

lemma UnitSpeeds.sub (a : UnitSpeeds x) (s : Finset V) : prod x ≤ ∏ b ∈ s, x b := by
  have e : (∏ b ∈ sᶜ, x b) ≤ 1 := by
    have t (u : Finset V) : (∏ b ∈ u, x b) ≤ 1 := by
      induction u using Finset.induction_on with
      | empty => simp
      | insert b u h ih =>
        rw [Finset.prod_insert h]
        exact (mul_le_of_le_one_right (a.pos _).le ih).trans (a.low _)
    exact t _
  rw [prod,← Finset.prod_mul_prod_compl s]
  exact mul_le_of_le_one_right (Finset.prod_pos fun i _ => a.pos i).le e

lemma UnitSpeeds.one (a : UnitSpeeds x) : prod x ≤ 1 := by simpa using a.sub ∅
lemma UnitSpeeds.single (a : UnitSpeeds x) (i : V) : prod x ≤ x i := by simpa using a.sub {i}

lemma UnitSpeeds.triple (a : UnitSpeeds x) (ab : b₁ ≠ b₂) (ac : b₁ ≠ b₃) (bc : b₂ ≠ b₃) :
    prod x ≤ x b₁ * x b₂ * x b₃ := by
  simpa [Finset.prod_insert,ab,ac,bc,mul_assoc] using a.sub {b₁,b₂,b₃}

lemma UnitSpeeds.quad (a : UnitSpeeds x) (ab : b₁ ≠ b₂) (ac : b₁ ≠ b₃) (bc : b₂ ≠ b₃)
    (ad : b₁ ≠ b₄) (bd : b₂ ≠ b₄) (cd : b₃ ≠ b₄) :
    prod x ≤ x b₁ * x b₂ * x b₃ * x b₄ := by
  simpa [Finset.prod_insert,ab,ac,bc,ad,bd,cd,mul_assoc] using a.sub {b₁,b₂,b₃,b₄}

def touches (c : Circuit V) (i v : V) := v = i ∨ v = c.after i

def goal (c : Circuit V) (x : V → ℝ) (i j : V) (W : ℝ) :=
  prod x ≤ W ∧ ∀ v, touches c i v → touches c j v →
    prod x ≤ W * x v ∧ (1 ≤ W ∨
    ∃ e, (touches c i e ∨ touches c j e) ∧ prod x ≤ W * x v * x e ^ 4)

lemma goal.flip (a : goal c x i j W₁) : goal c x j i W₁ := by
  refine ⟨a.1,fun v u h => ⟨(a.2 v h u).1,(a.2 v h u).2.imp_right ?_⟩⟩
  rintro ⟨e,s,l⟩
  exact ⟨e,s.symm,l⟩

lemma simple (c : Circuit V) (a : UnitSpeeds x) (i j : V) : goal c x i j 1 :=
  ⟨a.one,fun v _ _ => ⟨by simpa using a.single v,Or.inl le_rfl⟩⟩

lemma gain (c : Circuit V) (a : UnitSpeeds x) (j : V) (g e : V)
    (h : touches c i e) (ng : ¬touches c i g) : goal c x i j (x g / x e^4) := by
  have he := a.pos e
  have b := a.single g
  have u := le_div_self (a.pos g).le (pow_pos he 4) (pow_le_one₀ he.le (a.low e))
  refine ⟨b.trans u,?_⟩
  intro v hv _
  have ne : g ≠ v := fun e => ng (e.symm ▸ hv)
  have m : prod x ≤ x g * x v := by simpa [ne] using a.sub {g,v}
  refine ⟨m.trans (mul_le_mul_of_nonneg_right u (a.pos _).le),Or.inr ⟨e,Or.inl h,?_⟩⟩
  exact m.trans_eq (by field_simp)

end
end CoulombR12.CycleSpeed
