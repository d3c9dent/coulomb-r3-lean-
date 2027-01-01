import CoulombR12.CycleIntegral.Lag

/-! R12 encounter:cybound with explicit D, Q and N dependence and the signed-time condition. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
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

def toll (V : Type) [Fintype V] (C R N η : ℝ) :=
  allowance (inflate V C) R N η 1

structure Data (F : FlowData a T) (C D R D₁ B η : ℝ) (K : Set PhasePoint)
    (p q : V → ℝ) (G : Set (V → ℝ)) (n : ℕ) : Prop extends Plan a T C D K p q G where
  rp : 0 < R
  vol : volume K ≤ ENNReal.ofReal R
  upper : ∀ i, p i ≤ D₁
  lower : ∀ i, (n:ℝ)^(-B) ≤ p i
  paid : CycleLong.Price F.toDensity K a (Local.localTime F.toDensity.M) D₁ B η n
  neg : ∀ t ∈ G, ∀ i, trueTime (p i) (q i) (t i)

variable {A₀ : V → Force T} {L₀ : V → ℝ}

def due (C R N η : ℝ) (L₀ : V → ℝ) (i : V) :=
  allowance (inflate V C) R N η (L₀ i)

lemma Data.fee_pos (c : Circuit V) (h : Data F C D R D₁ B η K p q G n) :
    0 < toll V C R n η := by
  have cp : 0 < inflate V C := by linarith [raised c h.cp]
  have j := CycleLocal.fee_pos h.rp
  unfold toll allowance
  positivity

lemma Data.ready (c : Circuit V) (h : Data F C D R D₁ B η K p q G n)
    (z : ∀ i, (A₀ i).cost ≤ 1) (l : ∀ i, 1 ≤ L₀ i)
    (k : ∀ i, (A₀ i).cost ≤ L₀ i * p (c.after i)) :
    CycleTime.Ready c K (orbits F A₀) p q (due C R n η L₀) (cut V D) (inflate V C) G := by
  have cp : 0 < inflate V C := by linarith [raised c h.cp]
  refine h.toPlan.ready F c A₀ ?_ ?_
  · intro i
    have := zero_lt_one.trans_le (l i)
    have j := CycleLocal.fee_pos h.rp
    unfold due allowance
    positivity
  intro i
  refine ⟨_,fun t ht => ?_,CycleTime.ordinary F (A₀ i) h.km cp h.rp h.vol h.paid
    (z i) (l i) (k i) (h.upper _) (h.lower _) (h.pp _) (h.qp _) (h.pp _) (h.qp _)⟩
  exact ⟨⟨h.date t ht _,h.date t ht _⟩,abs_nonneg _,h.neg t ht _,h.neg t ht _⟩

lemma Data.free (c : Circuit V) (h : Data F C D R D₁ B η K p q G n) :
    CycleTime.Ready c K (orbits F (fun _ => 0)) p q
      (fun _ => toll V C R n η) (cut V D) (inflate V C) G :=
  h.ready c (A₀:=fun _ => 0) (L₀:=fun _ => 1) (by simp) (fun _ => le_rfl)
    (fun i => by simp;exact (h.pp _).le)

theorem cycle (c : Circuit V) (h : Data F C D R D₁ B η K p q G n)
    (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q) (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|) :
    bill c K (orbits F (fun _ => 0)) p q G ≤
      ENNReal.ofReal (mult V (amount V Q D C (toll V C R n η)) 1) :=
  gross c (h.free c) h.cp qp l (h.fee_pos c) (fun _ _ _ => (sq _).symm.le) lo

end
end CoulombR12.CycleIntegral
