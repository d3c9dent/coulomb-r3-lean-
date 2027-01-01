import CoulombR12.OccupiedCycle.Span

/-! Speed gain, for both the prescribed-gap hypothesis and the diameter on deleting an edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OccupiedCycle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
open CycleIntegral (Data mult count cut inflate amount toll)
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {r u s t d a T C R : ℝ} {K : Set PhasePoint} {F : FlowData a T}
  {D B η D₁ δ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ}
  {l h b w f v k e g b₁ b₂ b₃ b₄ : V} {Z : V → Motion} {p q J x : V → ℝ}
  {G E : Set (V → ℝ)} {Y M U W₁ Q : ℝ}
open CycleIntegral (Plan orbits localFee)
open CycleRate (coin)
open CycleFunds (volumeCap volume_bound)
open Spread (atom)
open Returns.Chart (Dates Twin)
variable {N L κ ξ : ℝ} {z₁ z₂ : PhasePoint} {S : Threshold W ν}

def bonus (C R D N η : ℝ) (m : ℕ) := cost C R D N η m * (C^2)^2 * Real.sqrt C

/-- The span condition after deleting g allows e anywhere on the circuit. -/
theorem gain (c : Circuit V) (b : Budget F C R B η K n)
    (h : Tests a T C D B n p q G) (eg : e ≠ g)
    (lo : ∀ t ∈ G, ∃ i j, i ≠ g ∧ j ≠ g ∧ D ≤ |t i-t j|) :
    ENNReal.ofReal (q e^2) * integral c K (orbits F (fun _ => 0)) C p q G ≤
      ENNReal.ofReal (bonus C R D n η (Fintype.card V) * Real.sqrt (q g)) := by
  have k := one_le_pow₀ h.one (n:=2)
  have l := DeletedGap.gain c (h.data b) k h.max eg lo
  have cp := h.cp
  have hi : q e^2 ≤ velScale C q e ^ 2 :=
    pow_le_pow_left₀ (h.vel e).le (le_mul_of_one_le_left (h.vel e).le h.one) _
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hi) (priced c K _ h.toScales G)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul' le_rfl l).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),velScale,Real.sqrt_mul cp.le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (bound c h.one k (volume_bound R).1 h.dp b.power) (sq_nonneg _))
      (by positivity)) (by positivity)).trans_eq ?_
  unfold bonus cost
  ring

lemma prescribed (c : Circuit V) (b : Budget F C R B η K n)
    (h : Tests a T C D B n p q G) (ei : touches c i e) (ng : ¬touches c i g)
    (l : ∀ t ∈ G, D ≤ Lag.gap c t i) :
    ENNReal.ofReal (q e^2) * integral c K (orbits F (fun _ => 0)) C p q G ≤
      ENNReal.ofReal (bonus C R D n η (Fintype.card V) * Real.sqrt (q g)) :=
  gain c b h (fun f => ng (f ▸ ei)) fun t ht =>
    ⟨c.after i,i,fun f => ng (.inr f.symm),fun f => ng (.inl f.symm),l t ht⟩

end
end CoulombR12.OccupiedCycle
