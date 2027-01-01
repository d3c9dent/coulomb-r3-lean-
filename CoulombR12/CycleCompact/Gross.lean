import CoulombR12.CycleCompact.Cover

/-! The close-date gain on both local and full time intervals. -/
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

open CycleIntegral (count cut cut_id inflate raised mult amount localFee orbits toll)

theorem gross (c : Circuit V) (a₀ : CycleTime.Ready c K Z p q J (cut V D) (inflate V C) G)
    (cp : 1 ≤ C) (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q) (mp : 0 < M)
    (joint : ∀ i j, j ≠ i → J i * J j ≤ M^2) (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|)
    (ct : 4 ≤ Fintype.card V) (ps : 0 < s) (ss : s ≤ 1)
    (f : ∀ t ∈ G, near (C*(s^3*D)) t) :
    bill c K Z p q G ≤ ENNReal.ofReal (mult V (amount V Q D C M) 1) *
      ENNReal.ofReal (count V^2*s) := by
  refine any a₀ (limit a₀ qp l mp joint) (raised c cp) ct (by rwa [cut_id c]) ps ss ?_
  rw [inflate,mul_assoc C,mul_left_comm (count V ^ 2),cut_id c]
  exact f

theorem lag (F : FlowData a T) (c : Circuit V) (A : V → Force T)
    (h : CycleIntegral.Plan a T C D K p q G) (rp : 0 < R) (v : volume K ≤ ENNReal.ofReal R)
    (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q)
    (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|) (u : C*D ≤ Local.localTime F.toDensity.M)
    (ct : 4 ≤ Fintype.card V) (ps : 0 < s) (ss : s ≤ 1)
    (f : ∀ t ∈ G, near (C*(s^3*D)) t) :
    bill c K (orbits F A) p q G ≤
      ENNReal.ofReal (mult V (amount V Q D C (localFee V C R)) 1) * ENNReal.ofReal (count V^2*s) := by
  have cp : 0 < inflate V C := by linarith [raised c h.cp]
  have up : 0 < localFee V C R := mul_pos (by positivity) (fee_pos rp)
  refine gross c (J:=fun _ => localFee V C R) ?_ h.cp qp l up (fun _ _ _ => (sq _).symm.le)
    lo ct ps ss f
  exact h.ready F c A (fun _ => up) fun i =>
    ⟨localDates F,fun t e => ⟨⟨h.date t e _,h.date t e _⟩,(h.span t e _ _).trans u⟩,
      rapid F (A i) h.km cp rp v (h.pp _) (h.qp _) (h.pp _) (h.qp _)⟩

theorem cycle (c : Circuit V) (h : CycleIntegral.Data F C D R D₁ B η K p q G n)
    (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q) (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|)
    (ct : 4 ≤ Fintype.card V) (ps : 0 < s) (ss : s ≤ 1)
    (f : ∀ t ∈ G, near (C*(s^3*D)) t) :
    bill c K (orbits F (fun _ => 0)) p q G ≤
      ENNReal.ofReal (mult V (amount V Q D C (toll V C R n η)) 1) * ENNReal.ofReal (count V^2*s) :=
  gross c (h.free c) h.cp qp l (h.fee_pos c) (fun _ _ _ => (sq _).symm.le) lo ct ps ss f

end
end CoulombR12.CycleCompact
