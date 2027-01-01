import CoulombR12.CycleCompact.Spare

/-! Using the short date interval at the exchanged lag offsets the common small speed. -/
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

lemma combined (a : CycleTime.Ready c K Z p q J D C G) (cp : 4 ≤ C)
    (ne : j ≠ i) (ki : k ≠ i) (kj : k ≠ j) (dp : 0 < δ)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (yn : 0 ≤ Y) (u : CycleSum.rate c q J D C i j * δ^2 ≤ Y^2)
    (b : CycleSum.rate c q J D C j k * L ≤ δ*Y^2)
    (d : v ≠ w) (sp : Spare c k v w) (lp : 0 < L)
    (extra : ∀ t ∈ G, |t v-t w| ≤ C*(L*D)) :
    bill c K Z p q G ≤ ENNReal.ofReal (3*Y) := by
  have pc : 0 < C := by linarith
  have h := CycleSum.cover (G:=G) c k a.dp cp dp
  unfold bill score
  refine (lintegral_mono_set h).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [←CycleSum.sum yn]
  apply add_le_add
  · have z := a.sub (a.meas.inter (on_m c k (C*(δ*D)))) inter_subset_left
    refine square z ne (z.large ki dp (fun t h => lo t h.1) (fun _ h => h.2))
      (z.large kj dp (fun t h => hi t h.1) (fun _ h => h.2)) ?_ yn ?_
    · have := a.pos i
      positivity
    refine le_trans (le_of_eq ?_) u
    unfold CycleSum.rate
    ring
  refine (lintegral_iUnion_le _ _).trans (tsum_le_tsum fun n => ?_)
  have z₁ : 0 < 4^n*δ := by positivity
  have z := a.sub (a.meas.inter ((high_m c k (4^n*δ*D)).inter
    (on_m c k (C*(4^n*δ*D))))) inter_subset_left
  refine square z kj (z.large kj z₁ (fun t h => hi t h.1) (fun _ h => h.2.2))
    (close z d sp z₁ lp (fun _ h => h.2.1) (fun _ h => h.2.2) (fun t h => extra t h.1))
    ?_ (by positivity) (CycleSum.step dp n ?_)
  · have := a.pos j
    positivity
  refine le_trans (le_of_eq ?_) b
  unfold CycleSum.rate
  ring

lemma adjacent_bound (a : CycleTime.Ready c K Z p q J D C G)
    (h : Limit c q J x D C Y) (cp : 4 ≤ C)
    (f : Fork c i j k e b₁ b₂ b₃) (m : ratio c x j k ≤ x e)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (d : v ≠ w) (sp : Spare c k v w) (ps : 0 < s)
    (extra : ∀ t ∈ G, |t v-t w| ≤ C*(s^3*D)) :
    bill c K Z p q G ≤ ENNReal.ofReal (3*(Y*s)) := by
  have py := h.pos
  have px := h.speeds.pos e
  refine combined a cp f.ne f.ki f.kj (mul_pos px ps) lo hi (by positivity)
    ?_ ?_ d sp (by positivity) extra
  · calc
      _ ≤ (Y^2 * ratio c x i j) * (x e*s)^2 :=
        mul_le_mul_of_nonneg_right (h.rate _ _ f.ne) (sq_nonneg _)
      _ = (Y*s)^2 * (ratio c x i j * x e^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (shared f h.speeds)
  calc
    _ ≤ Y^2*x e*s^3 := mul_le_mul_of_nonneg_right ((h.rate j k f.kj).trans
      (mul_le_mul_of_nonneg_left m (sq_nonneg _))) (by positivity)
    _ = _ := by ring

end
end CoulombR12.CycleCompact
