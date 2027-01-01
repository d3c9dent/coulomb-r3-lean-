import CoulombR12.CycleCompact.Join

/-! Cubic closeness of distinct dates gives a linear saving, including adjacent long lags. -/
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

lemma adjacent (a : CycleTime.Ready c K Z p q J D C G)
    (h : Limit c q J x D C Y) (cp : 4 ≤ C) (n : 4 ≤ Fintype.card V)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t (c.after i))
    (d : v ≠ w) (ps : 0 < s) (extra : ∀ t ∈ G, |t v-t w| ≤ C*(s^3*D)) :
    bill c K Z p q G ≤ ENNReal.ofReal (3*(Y*s)) := by
  rcases spare_or c (sep c n i) d with b|b
  · refine adjacent_bound a h cp (CycleSpeed.left c i) ?_ lo hi d b ps extra
    exact disjoint c h.speeds (CycleTime.distinct c i).symm
      (by rw [c.after_before]; exact c.after_ne i) (sep c n i).symm _
  refine adjacent_bound a h cp (CycleSpeed.right c i) ?_ hi lo d b ps extra
  refine disjoint c h.speeds (CycleTime.away c i).symm ?_ (c.after_ne _).symm _
  intro t
  apply sep c n i
  simpa only [c.before_after] using congrArg c.pred t

lemma separate (a : CycleTime.Ready c K Z p q J D C G)
    (h : Limit c q J x D C Y) (ne : j ≠ i) (m : ratio c x i j ≤ 1)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (d : v ≠ w) (sp : Spare c i v w) (ps : 0 < s) (ss : s ≤ 1)
    (extra : ∀ t ∈ G, |t v-t w| ≤ C*(s^3*D)) :
    bill c K Z p q G ≤ ENNReal.ofReal (3*(Y*s)) := by
  have py := h.pos
  have cp : 0 < C := by linarith [a.cp]
  have l := close a d sp zero_lt_one (by positivity : 0 < s^3)
    (by simpa only [one_mul] using lo)
    (fun t b => by rw [one_mul];exact a.span t b _ _) extra
  rw [one_pow,div_one] at l
  refine square a ne l (a.ordinary _ hi) (by have := a.pos i; positivity) (by positivity) ?_
  calc
    _ = CycleSum.rate c q J D C i j * s^3 := by unfold CycleSum.rate;ring
    _ ≤ Y^2 * s^3 := mul_le_mul_of_nonneg_right
      ((h.rate i j ne).trans (mul_le_of_le_one_right (sq_nonneg _) m)) (by positivity)
    _ ≤ (Y*s)^2 := by
      rw [mul_pow,pow_succ s 2]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) ss) (sq_nonneg _)
    _ ≤ _ := by rw [mul_pow 3]; exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

theorem two (a : CycleTime.Ready c K Z p q J D C G)
    (h : Limit c q J x D C Y) (cp : 4 ≤ C) (n : 4 ≤ Fintype.card V) (ne : j ≠ i)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (d : v ≠ w) (ps : 0 < s) (ss : s ≤ 1)
    (extra : ∀ t ∈ G, |t v-t w| ≤ C*(s^3*D)) :
    bill c K Z p q G ≤ ENNReal.ofReal (3*(Y*s)) := by
  by_cases b : j = c.after i
  · subst j; exact adjacent a h cp n lo hi d ps extra
  by_cases e : i = c.after j
  · subst i; exact adjacent a h cp n hi lo d ps extra
  rcases spare_or c ne.symm d with g|g
  · exact separate a h ne ((disjoint c h.speeds ne.symm e (Ne.symm b) i).trans (h.speeds.low i))
      lo hi d g ps ss extra
  exact separate a h ne.symm ((disjoint c h.speeds ne b (Ne.symm e) i).trans (h.speeds.low i))
    hi lo d g ps ss extra

end
end CoulombR12.CycleCompact
