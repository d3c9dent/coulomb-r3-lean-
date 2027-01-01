import CoulombR12.CycleTime.Ready

/-! Additional time savings hold even if one of the observed dates is shared. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTime
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}

lemma distinct (c : Circuit V) (i : V) : c.pred i ≠ c.after i := by
  intro e
  apply c.no_return i (n:=2) (by decide) c.size
  exact (congrArg c.pred e).trans (c.before_after i)

lemma away (c : Circuit V) (i : V) : c.after (c.after i) ≠ i := by
  intro e
  exact distinct c i ((congrArg c.pred e.symm).trans (c.before_after _))

variable {Z : V → Motion} {p q J : V → ℝ} {G E : Set (V → ℝ)} {k : V}

lemma Ready.free (a : Ready c K Z p q J D C G) (i : V)
    (rp : 0 < r) (lower : ∀ t ∈ G, r*D ≤ Lag.gap c t i)
    (upper : ∀ t ∈ G, Lag.gap c t i ≤ C*(r*D)) :
    CycleBox.slice c K Z p q i (volume.restrict G) ≤
      ENNReal.ofReal (size c q J D C i * C / r^2) :=
  a.estimate i (c.ne i) (distinct c i) (c.ne i).symm rp (by linarith [a.cp]) lower upper
    (fun t h => a.span t h _ _)

lemma Ready.large (a : Ready c K Z p q J D C G) (ne : k ≠ i)
    (rp : 0 < r) (lower : ∀ t ∈ G, D ≤ Lag.gap c t i)
    (extra : ∀ t ∈ G, Lag.gap c t k ≤ C*(r*D)) :
    CycleBox.slice c K Z p q i (volume.restrict G) ≤
      ENNReal.ofReal (size c q J D C i * C * r) := by
  have h : ∀ t ∈ G, 1*D ≤ Lag.gap c t i := by simpa
  have u : ∀ t ∈ G, Lag.gap c t i ≤ C*(1*D) := fun t b => by
    rw [one_mul];exact a.span t b _ _
  have l := mul_pos (show 0 < C by linarith [a.cp]) rp
  have x : ∀ t ∈ G, |t (c.after k) - t k| ≤ (C*r)*D := fun t b =>
    (extra t b).trans_eq (mul_assoc ..).symm
  by_cases b : k = c.after i
  · subst k
    simpa only [one_pow,div_one,mul_assoc] using
      a.estimate i (away c i) (c.after_ne _) (c.after_ne _).symm zero_lt_one l h u x
  simpa only [one_pow,div_one,mul_assoc] using
    a.estimate i ne b (c.after_ne k) zero_lt_one l h u
      (fun t g => (abs_sub_comm ..).trans_le (x t g))

lemma Ready.ordinary (a : Ready c K Z p q J D C G) (i : V)
    (lower : ∀ t ∈ G, D ≤ Lag.gap c t i) :
    CycleBox.slice c K Z p q i (volume.restrict G) ≤
      ENNReal.ofReal (size c q J D C i * C) := by
  simpa using a.free i zero_lt_one (by simpa)
    (fun t b => by rw [one_mul];exact a.span t b _ _)

end
end CoulombR12.CycleTime
