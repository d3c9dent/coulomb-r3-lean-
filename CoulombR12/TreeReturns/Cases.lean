import CoulombR12.UnmarkedTable.Alarms
import CoulombR12.MarkDetails.Payment
import CoulombR12.TerminalDetails.Below
import CoulombR12.PinForceDetails.Width

/-! Derive the three rows directly from physical alarms, retaining the logarithmic slack as a parameter. The low row excludes the positive product case. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeReturns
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

def Row (a b ψ j δ : ℝ) :=
  (j = (ψ/2)/20 ∧ -(ψ/2)/20 ≤ a+δ ∧ ψ/2 ≤ max a b + δ) ∨
  (j = a-ψ/1000 ∧ (ψ/1000)/2 ≤ a+δ) ∨
  (j = a+4*(ψ/1000) ∧ -2*(ψ/1000) ≤ a+δ ∧ ψ/2 ≤ b+δ)

lemma exponent (nn : 1 < N) (m : L ≤ N^δ) (p : N^x ≤ L*N^y) : x ≤ y+δ := by
  have np := zero_lt_one.trans nn
  have b := p.trans (mul_le_mul_of_nonneg_right m (Real.rpow_nonneg np.le y))
  rw [←Real.rpow_add np,add_comm] at b
  exact le_of_not_gt (fun h => (Real.rpow_lt_rpow_of_exponent_lt nn h).not_ge b)

theorem rows (h0 : P.t₀ = 0) (n₁ : 1 < P.N)
    (hit : Marks.noMark e T Tbar A ψ ℓ P.t₁)
    (hi : primary e ≤ 2*P.N^a) (kn : 1 ≤ K)
    (f : e.initialScale*Marks.wt e T Tbar A P.t₁ ≤ K*primary e)
    (bnd : UnmarkedTable.Witness e T Tbar A ψ b) (loss : 2*K ≤ P.N^δ) :
    ∃ j, Row a b ψ j δ ∧
      UnmarkedTable.Pair e ℓ (2*Marks.wide P.N (j/2) e.initialScale) := by
  have two : 2 ≤ P.N^δ := (le_mul_of_one_le_right (by norm_num) kn).trans loss
  have nn := zero_lt_one.trans n₁
  rcases UnmarkedTable.table h0 n₁.le hit hi kn f bnd with ⟨y,t,g⟩|⟨y,t⟩|⟨y,t,g⟩
  · refine ⟨(ψ/2)/20,Or.inl ⟨rfl,?_,exponent n₁ loss g⟩,UnmarkedTable.pair h0 ?_⟩
    · rw [neg_div]
      exact exponent n₁ two t
    exact y.trans (le_mul_of_one_le_left ((Real.rpow_nonneg nn.le _).trans y) (by norm_num))
  · exact ⟨_,Or.inr (Or.inl ⟨rfl,exponent n₁ two t⟩),UnmarkedTable.pair h0 y⟩
  exact ⟨_,Or.inr (Or.inr ⟨rfl,exponent n₁ two t,exponent n₁ two g⟩),UnmarkedTable.pair h0 y⟩

theorem low_row (pp : 0 < ψ) (small : δ < (ψ/1000)/4)
    (row : Row a b ψ j δ) (low : a < (ψ/1000)/4) :
    -(ψ/2)/20-δ ≤ a ∧ ψ/2-δ ≤ b ∧ j ≤ (ψ/2)/20 ∧ j ≠ a-ψ/1000 := by
  rcases row with ⟨rfl,u,k⟩|⟨_,k⟩|⟨rfl,u,k⟩
  · rcases max_choice a b with z|z <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · linarith
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end
end CoulombR12.TreeReturns
