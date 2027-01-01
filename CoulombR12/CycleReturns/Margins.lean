import CoulombR12.TerminalDetails.Limits

/-! All branches pay the common budget for both bridge conventions. Reserve μ₁/4 beyond the printed cost to cover logarithms and the arbitrarily small return loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CycleReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}
open CoulombR12.Tree (μ₀)
variable {q μ γ : ℝ} {U : Returns.Force T}

open PaperPowers
open CoulombR12.Tree (d₀)
variable {d ζ : ℝ}

theorem mark (prev : Earlier w J₀ ψ ζ) : ψ < μ₁/1000 := by
  have g := prev.marks.fine.trans_le ((min_le_right ..).trans
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  have m : (1:ℝ) ≤ ((w.g:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have x : 1000*ψ ≤ theta J₀ ψ := by
    unfold theta
    linarith only [prev.marks.pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) J₀) prev.marks.pos.le]
  have y := le_mul_of_one_le_left (show 0 ≤ theta J₀ ψ by linarith only [prev.marks.pos,x])
    ((show (1:ℝ) ≤ 10^8 by norm_num).trans (le_mul_of_one_le_right (by norm_num) m))
  linarith only [x,g,y]

theorem margin (prev : Earlier w J₀ ψ ζ) (t : τ ≤ w.p.nu) (tp : 0 ≤ τ)
    (choice : d = Scales.maximum w ∨ d = 2*w.p.lam) (sub : G ≤ w.g) :
    TwoWeights.loss w + ψ + (ψ/2)/5 + 12*d*G + 10*τ + μ₁/4 < μ₁/2 := by
  have z := (both_losses prev t choice).1
  have m := mul_le_mul_of_nonneg_left sub
    (by positivity [AnglePayment.bridges prev choice] : (0:ℝ) ≤ 12*d)
  have u : 0 ≤ 100*(w.g:ℝ)*theta J₀ ψ := by unfold theta;positivity [prev.marks.pos]
  unfold TwoWeights.loss
  linarith only [z,m,u,mark prev,room.1,tp]

def target (τ d G : ℝ) := -1 - 10*τ - 12*d*G - μ₁/4

theorem all_costs (prev : Earlier w J₀ ψ ζ) (t : τ ≤ w.p.nu) (tp : 0 ≤ τ)
    (choice : d = Scales.maximum w ∨ d = 2*w.p.lam) (sub : G ≤ w.g)
    (l : ℓ ≤ TwoWeights.loss w + ψ) :
    (1-μ₁/2 ≤ x → -x-μ₁+ℓ < target τ d G) ∧
    -1-μ₁+ℓ+(ψ/2)/5 < target τ d G ∧
    -1+2*μ₀+ℓ-d₀ < target τ d G ∧
    -1-Initial.ud+8*μ₀+ℓ < target τ d G ∧
    (1-d₀/4 ≤ x → -x+ℓ-d₀ < target τ d G) ∧
    -1+ℓ+(ψ/2)/5-Fan.η/1000 < target τ d G ∧
    -1+ℓ+(ψ/2)/5-16*μ₁ < target τ d G ∧
    (1-Fan.η/6 ≤ x → -x+ℓ-Fan.η/4 < target τ d G) ∧
    (μ₀-μ₁ ≤ x → -1-x/4+ℓ+48*μ₁ < target τ d G ∧
      -1-x/4+ℓ+296*μ₁ < target τ d G) := by
  have z := margin prev t tp choice sub
  have m : 5000*μ₁ ≤ μ₀ ∧ 90*μ₀ ≤ d₀ ∧ 90*μ₀ ≤ Initial.ud ∧ 12000*μ₀ ≤ Fan.η :=
    by norm_num [μ₁,μ₀,d₀,Fan.η,Initial.ud]
  unfold target
  refine ⟨fun hh => ?_,?_,?_,?_,fun hh => ?_,?_,?_,fun hh => ?_,fun hh => ⟨?_,?_⟩⟩ <;>
    linarith [prev.marks.pos,room.1]

end
end CoulombR12.CycleReturns
