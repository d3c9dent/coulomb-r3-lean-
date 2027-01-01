import CoulombR12.SpanDetails.Charge
import CoulombR12.CycleIntegral.Forced
import CoulombR12.SpanPrices.Spread

/-! The full separated cycle when one vertex carries a prescribed force. Only the square root of one cubic enlargement remains. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N C Q M p q r h R K δ α ψ ε ι τ L : ℝ} {n : ℕ}

open Passages Passages.Angles Returns
open CoulombR3.Section2.Background
open ClampedField (Scale)
attribute [local irreducible] Force.go Density.move
variable {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground} {cal : Calibration B}
    {f : Profile P e.left e.right} {T σ C₇ a D d β η u : ℝ} {U : Force T} {A : Graph.Settings}
    {Z : Set PhasePoint} {F : FlowData a T} {S : Scale}
open CoulombR3.Section3 Lag CycleIntegral CycleTime CycleSum
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {x : V}
    {D₁ : ℝ} {ρ ω : V → ℝ} {G : Set (V → ℝ)}
set_option linter.unusedSectionVars false

def free (V : Type) [Fintype V] (Q D C R N η : ℝ) :=
  mult V (amount V Q D C (toll V C R N η)) 1

lemma single (c : Circuit V) (h : Data F C D R D₁ β η Z ρ ω G n)
    (lp : 1 ≤ L) :
    Real.sqrt (toll V C R n η * allowance (inflate V C) R n η L) ≤
      toll V C R n η * Real.sqrt (L^3) := by
  have a : 0 < inflate V C := by linarith [raised c h.cp]
  have y := h.fee_pos c
  have b := CycleLocal.fee_pos h.rp
  have l := one_le_pow₀ (n:=3) lp
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ L^3),sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ y.le
  unfold toll allowance
  rw [add_mul,one_pow,mul_one]
  exact add_le_add (le_mul_of_one_le_right (by positivity) l) le_rfl

lemma linear (c : Circuit V) (h : Data F C D R D₁ β η Z ρ ω G n)
    (qp : 1 ≤ Q) (lp : 1 ≤ L) :
    mult V (amount V Q D C
        (Real.sqrt (toll V C R n η * allowance (inflate V C) R n η L))) 1 ≤
      free V Q D C R n η * Real.sqrt (L^3) := by
  have a : 0 < inflate V C := by linarith [raised c h.cp]
  have y : 0 < count V := by linarith [card c]
  have b : 0 < cut V D := by unfold cut;positivity [h.dp]
  have k : 0 ≤ mult V (amount V Q D C 1) 1 := by
    have r := CycleSpeed.cap_pos (Fintype.card V) qp a b zero_lt_one
    unfold mult amount
    positivity
  refine le_trans ?_ (le_of_eq (show mult V (amount V Q D C 1) 1 *
      (toll V C R n η * Real.sqrt (L^3)) = _ by
        unfold free mult amount CycleSpeed.cap
        ring))
  apply le_trans _ (mul_le_mul_of_nonneg_left (single c h lp) k)
  unfold mult amount CycleSpeed.cap
  exact le_of_eq (by ring)

/-- Only one endpoint can incur the cubic enlargement. Cauchy-Schwarz
puts its square root, not its cube, into the actual cycle price. -/
theorem off (c : Circuit V) (h : Data F C D R D₁ β η Z ρ ω G n)
    (qp : 1 ≤ Q) (l : ∀ b, ω b ≤ Q) (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|)
    (H : V → Force T) (x : V) (other : ∀ i, i ≠ x → H i = 0)
    (unit : (H x).cost ≤ 1) (n₁ : 1 ≤ (n:ℝ)) (mn : 0 ≤ M)
    (lp : 0 ≤ L) (size : (H x).cost ≤ L*Marks.raw n (M/2))
    (rl : SpanPrices.floor n μ₁ ≤ ρ (c.after x)) :
    bill c Z (orbits F H) ρ ω G ≤
      ENNReal.ofReal (free V Q D C R n η * (Real.sqrt ((1+L)^3) * (n:ℝ)^(3*M/4+3*μ₁/2))) := by
  have ⟨b,z⟩ := enough (zero_lt_one.trans_le n₁) lp rl size
  refine (forced c h qp l lo H x other unit b z).trans
    (ENNReal.ofReal_le_ofReal ((linear c h qp b).trans ?_))
  have a : 0 < inflate V C := by linarith [raised c h.cp]
  have y : 0 < count V := by linarith [card c]
  have u : 0 < cut V D := by unfold cut;positivity [h.dp]
  have r := CycleSpeed.cap_pos (Fintype.card V) qp a u (h.fee_pos c)
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ free V Q D C R n η by unfold free mult amount;positivity)
  exact SpanPrices.hs n₁ CyclePowers.positive.le mn lp
    (show 0 ≤ L * Marks.raw n (M/2) by unfold Marks.raw;positivity) le_rfl

end
end CoulombR12.SpanDetails
