import CoulombR12.CycleSpeed.Exchange

/-! Choose a third gap by comparing just the two neighbouring speeds. -/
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

lemma left (c : Circuit V) (i : V) :
    Fork c i (c.after i) (c.pred i) (c.after i) i (c.after (c.after i)) (c.pred i) :=
  ⟨c.after_ne i,c.ne i,distinct c i,fun _ h => by unfold touches at h; tauto,
    Or.inr rfl,Or.inl rfl,(away c i).symm,(c.after_ne _).symm,c.after_ne _,
    (c.ne _).symm,(distinct c _).symm,fun _ => rfl,fun _ => mul_comm _ _,
    fun _ => by rw [speed,c.after_before,mul_comm]⟩

lemma right (c : Circuit V) (i : V) :
    Fork c (c.after i) i (c.after (c.after i)) (c.after i)
      (c.after (c.after i)) i (c.after (c.after (c.after i))) :=
  ⟨(c.after_ne i).symm,c.after_ne _,away c i,fun _ h => by unfold touches at h; tauto,
    Or.inl rfl,Or.inr rfl,away c _,c.after_ne _,(c.after_ne _).symm,
    (c.after_ne _).symm,(away c _).symm,fun _ => mul_comm _ _,fun _ => rfl,
    fun _ => rfl⟩

def scheme (c : Circuit V) (x : V → ℝ) (i j : V) (W : ℝ) :=
  ratio c x i j ≤ W ∨ ∃ (k : V) (δ : ℝ), k ≠ i ∧ k ≠ j ∧ 0 < δ ∧
    ratio c x i j * δ^2 ≤ W ∧ ratio c x j k ≤ δ * W

lemma Fork.scheme (a : Fork c i j k v b₁ b₂ b₃) (u : UnitSpeeds x)
    (w : goal c x i j W₁) (l : x b₁ ≤ x b₂) : scheme c x i j W₁ :=
  (a.pay u w l).imp_right fun y => ⟨k,_,a.ki,a.kj,div_pos (u.pos _) (u.pos _),y⟩

lemma adjacent (u : UnitSpeeds x) (w : goal c x i (c.after i) W₁) :
    scheme c x i (c.after i) W₁ ∨ scheme c x (c.after i) i W₁ := by
  rcases le_total (x i) (x (c.after (c.after i))) with h|h
  · exact Or.inl ((left c i).scheme u w h)
  exact Or.inr ((right c i).scheme u w.flip h)

lemma arrange (u : UnitSpeeds x) (ne : j ≠ i) (w : goal c x i j W₁) :
    scheme c x i j W₁ ∨ scheme c x j i W₁ := by
  by_cases h : j = c.after i
  · subst j; exact adjacent u w
  by_cases r : i = c.after j
  · subst i; exact (adjacent u w.flip).symm
  exact Or.inl (Or.inl (u.cut i j w ne.symm r (Ne.symm h)))

end
end CoulombR12.CycleSpeed
