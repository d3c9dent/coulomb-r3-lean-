import CoulombR12.CycleIntegral.Cycle

/-! A pair of close dates leaves a free coordinate for at least one of two distinct lags. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleCompact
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
open CycleSpeed
variable {s₀ w₀ : ℝ} {j₁ j₂ : V}

def Spare (c : Circuit V) (i v w : V) :=
  (v ≠ i ∧ v ≠ c.after i) ∨ (w ≠ i ∧ w ≠ c.after i)

lemma spare_or (c : Circuit V) (ne : i ≠ j) (d : v ≠ w) :
    Spare c i v w ∨ Spare c j v w := by
  have eq (i : V) (a : ¬ Spare c i v w) : s(v,w) = s(i,c.after i) := by
    have h : v = i ∨ v = c.after i := by
      by_contra! e
      exact a (.inl e)
    have g : w = i ∨ w = c.after i := by
      by_contra! e
      exact a (.inr e)
    rw [Sym2.eq_iff]
    rcases h with rfl|rfl <;> rcases g with g|g <;> simp_all
  by_contra! p
  rcases Sym2.eq_iff.mp ((eq i p.1).symm.trans (eq j p.2)) with t|⟨t,r⟩
  · exact ne t.1
  exact CycleTime.away c i ((congrArg c.after r).trans t.symm)

lemma close (a : CycleTime.Ready c K Z p q J D C G) (d : v ≠ w)
    (sp : Spare c i v w) (rp : 0 < r) (lp : 0 < L)
    (lower : ∀ t ∈ G, r*D ≤ Lag.gap c t i)
    (upper : ∀ t ∈ G, Lag.gap c t i ≤ C*(r*D))
    (extra : ∀ t ∈ G, |t v-t w| ≤ C*(L*D)) :
    CycleBox.slice c K Z p q i (volume.restrict G) ≤
      ENNReal.ofReal (CycleTime.size c q J D C i*C*L / r^2) := by
  have h := mul_pos (show 0 < C by linarith [a.cp]) lp
  have e : ∀ t ∈ G, |t v-t w| ≤ (C*L)*D := fun t g => (extra t g).trans_eq (mul_assoc ..).symm
  rw [mul_assoc]
  rcases sp with b|b
  · exact a.estimate i b.1 b.2 d.symm rp h lower upper e
  exact a.estimate i b.1 b.2 d rp h lower upper
    (fun t g => (abs_sub_comm ..).trans_le (e t g))

lemma sep (c : Circuit V) (m : 4 ≤ Fintype.card V) (i : V) :
    c.pred i ≠ c.after (c.after i) := by
  intro h
  have b := c.no_return i (by decide : 0 < 3) m
  apply b
  change c.pred (c.pred (c.pred i)) = i
  rw [h,c.before_after,c.before_after]

lemma disjoint (c : Circuit V) (a : UnitSpeeds x)
    (d : i ≠ j) (e : i ≠ c.after j) (f : c.after i ≠ j) (v : V) :
    ratio c x i j ≤ x v := by
  refine a.cut i j ⟨a.single v,?_⟩ d e f
  rintro u (rfl|rfl) (b|b)
  · exact (d b).elim
  · exact (e b).elim
  · exact (f b).elim
  exact (d (c.pred.symm.injective b)).elim

lemma shared (a : Fork c i j k v b₁ b₂ b₃) (u : UnitSpeeds x) :
    ratio c x i j * (x v)^2 ≤ 1 := by
  have pv := u.pos v
  have pa := u.pos b₁
  have pb := u.pos b₂
  have m := u.triple a.ab a.av a.bv
  have t := u.pos_prod
  rw [ratio,a.first,a.second,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = prod x * prod x^3 * x v^2 := by ring
    _ ≤ x v * (x b₁*x b₂*x v)^3 * x v^2 := by gcongr; exact u.single _
    _ = _ := by ring

end
end CoulombR12.CycleCompact
