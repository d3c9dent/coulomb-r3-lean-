import CoulombR12.OccupiedCycle.Event

/-! The precise D^(m−4) bound for every circuit and every measurable set of admissible dates. -/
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

def cost (C R D N η : ℝ) (m : ℕ) :=
  (C^7)^m * spanPrice C (volumeCap R) (C^2) D N η m

lemma form (C R D N η : ℝ) (m : ℕ) :
    cost C R D N η m = ((C^7)^m * coin C (volumeCap R) (C^2) m) *
      N^η * D^((m:ℤ)-4) := by unfold cost spanPrice;ring

theorem lag (F : FlowData a T) (c : Circuit V) (A : V → Force T)
    (h : DatesOf a T C D p q G) (m : MeasurableSet K)
    (v : K ⊆ closedBall (0:PhasePoint) R)
    (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|) (u : C*D ≤ Local.localTime F.toDensity.M) :
    integral c K (orbits F A) C p q G ≤
      ENNReal.ofReal (cost C R D 1 0 (Fintype.card V)) := by
  have l := CycleIntegral.lag F c A (h.plan m) (volume_bound R).1
    ((measure_mono v).trans (volume_bound R).2) (one_le_pow₀ h.one (n:=2)) h.max lo u
  have cp := h.cp
  refine (priced c K _ h.toScales G).trans ?_
  rw [cost,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (l.trans (ENNReal.ofReal_le_ofReal
    (standard c h.one (one_le_pow₀ h.one) (volume_bound R).1 h.dp (by simp))))

theorem cycle (c : Circuit V) (b : Budget F C R B η K n)
    (h : Tests a T C D B n p q G)
    (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|) :
    integral c K (orbits F (fun _ => 0)) C p q G ≤
      ENNReal.ofReal (cost C R D n η (Fintype.card V)) := by
  have l := CycleIntegral.cycle c (h.data b) (one_le_pow₀ h.one (n:=2)) h.max lo
  have cp := h.cp
  refine (priced c K _ h.toScales G).trans ?_
  rw [cost,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (l.trans (ENNReal.ofReal_le_ofReal
    (bound c h.one (one_le_pow₀ h.one) (volume_bound R).1 h.dp b.power)))

end
end CoulombR12.OccupiedCycle
