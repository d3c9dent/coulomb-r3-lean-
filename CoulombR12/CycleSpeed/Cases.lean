import CoulombR12.CycleSpeed.Unit

/-! Disjoint gaps, or an exchange with the gap on the far side of the slower neighbour. -/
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

def ratio (c : Circuit V) (x : V → ℝ) (i j : V) :=
  prod x ^ 4 / (speed c x i * speed c x j)^3

lemma UnitSpeeds.cut (a : UnitSpeeds x) (i j : V) (g : goal c x i j W₁)
    (ab : i ≠ j) (ad : i ≠ c.after j) (bc : c.after i ≠ j) :
    ratio c x i j ≤ W₁ := by
  have bd : c.after i ≠ c.after j := fun e => ab (c.pred.symm.injective e)
  have p : 0 < speed c x i * speed c x j :=
    mul_pos (mul_pos (a.pos _) (a.pos _)) (mul_pos (a.pos _) (a.pos _))
  have l : prod x ≤ speed c x i * speed c x j :=
    (a.quad (c.after_ne i).symm ab bc ad bd (c.after_ne j).symm).trans_eq (mul_assoc ..)
  rw [ratio,div_le_iff₀ (pow_pos p 3),pow_succ',mul_comm (prod x)]
  exact (mul_le_mul (pow_le_pow_left₀ a.pos_prod.le l 3) g.1 a.pos_prod.le (pow_pos p 3).le).trans_eq
    (mul_comm ..)

structure Fork (c : Circuit V) (i j k v b₁ b₂ b₃ : V) : Prop where
  ne : j ≠ i
  ki : k ≠ i
  kj : k ≠ j
  sides : ∀ e, touches c i e ∨ touches c j e → e = b₁ ∨ e = b₂ ∨ e = v
  left : touches c i v
  right : touches c j v
  ab : b₁ ≠ b₂
  av : b₁ ≠ v
  bv : b₂ ≠ v
  ah : b₁ ≠ b₃
  vh : v ≠ b₃
  first : ∀ x, speed c x i = x b₁ * x v
  second : ∀ x, speed c x j = x b₂ * x v
  third : ∀ x, speed c x k = x b₁ * x b₃

lemma Fork.exchange (a : Fork c i j k v b₁ b₂ b₃) (u : UnitSpeeds x) :
    ratio c x j k = x v / x b₃ * (ratio c x i j * (x v/x b₃)^2) := by
  have pv := u.pos v
  have pa := u.pos b₁
  have pb := u.pos b₂
  have ph := u.pos b₃
  rw [ratio,ratio,a.first,a.second,a.third]
  field_simp

lemma Fork.simple (a : Fork c i j k v b₁ b₂ b₃) (u : UnitSpeeds x)
    (d : prod x ≤ W₁*x v*x v^4) : ratio c x i j ≤ W₁ := by
  have pv := u.pos v
  have pa := u.pos b₁
  have pb := u.pos b₂
  have m := u.triple a.ab a.av a.bv
  rw [ratio,a.first,a.second,div_le_iff₀ (by positivity)]
  have t := u.pos_prod
  have wp : 0 < W₁ := pos_of_mul_pos_left (pos_of_mul_pos_left (t.trans_le d)
    (by positivity)) pv.le
  calc
    _ = prod x * prod x^3 := pow_succ' _ _
    _ ≤ (W₁*x v*x v^4) * (x b₁*x b₂*x v)^3 := by gcongr
    _ = W₁ * (x b₁*x v*(x b₂*x v))^3 * x v^2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ pv.le (u.low v))

end
end CoulombR12.CycleSpeed
