import CoulombR12.SpreadIntegral.Rate
import CoulombR12.CycleRate.Tree

/-! At one spatial, velocity and span bin integrate the signed comparison cost against the full product of pin densities and the root volume. The normalized chord can depend on every measured pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpreadIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open TreeVolume (Config)
open Spread (Layout)
open CycleVisit
set_option linter.unusedSectionVars false
attribute [local irreducible] Returns.Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d J E s t p q u v w H G A M τ : ℝ}
  {F : FlowData a T} {K : Set PhasePoint} {h : Layout D I} {i j : V} {Y : Config I}
  {l : 2 ≤ D.dist i j} {ρ : ℝ → ℝ≥0∞}

open TreeVolume (integrate pinLaw)
variable {n k : ℕ} {U S : ℝ} {ν : I → RoughPin → ℝ≥0∞} {f : Config I → ℝ → ℝ≥0∞}

theorem spreadtwo
    (data : CycleRate.Input F 6 (d/2) U Q η K n) (ct : Fintype.card V ≤ k)
    (m : CycleDensity.maxScale S r ≤ Q)
    (j₀ : CycleRate.Fits n Q (16*J*max p (d*tolerance n M τ)) (J*(q+tolerance n M τ)))
    (nn : 1 ≤ (n:ℝ)) (r₀ : 1 ≤ r) (l₀ : 0 ≤ L) (cp : 2*(r+4) ≤ S)
    (me : ∀ i, Measurable (ν i)) (fin : ∀ i y, ν i y ≠ ⊤)
    (fits : ∀ i, CycleDensity.Fits n r T a L (ν i))
    (mn : 0 ≤ M) (an : 0 ≤ A) (tn : 0 ≤ τ) (jp : 1 ≤ J) (wp : 0 < w)
    (gn : 0 ≤ G) (hp : 0 ≤ H) (floor : (n:ℝ)^(-(1/3:ℝ)) ≤ q)
    (cap : q+tolerance n M τ ≤ Q) (gap : (n:ℝ)^(-(2*A)) ≤ 6*G*d*w)
    (mass : ∀ Y, (∫⁻ t, f Y t) ≤ 1)
    (density : ∀ Y t, f Y t ≤ ENNReal.ofReal (H/((n:ℝ)*w*p^3*q)))
    (hit : ∀ Y t, f Y t ≠ 0 → Meet h F i j l Y K t (d/2) J E (tolerance n M τ)
      p q (max p (d*tolerance n M τ)) (q+tolerance n M τ)) :
    integrate (pinLaw ν) (fun Y => ∫⁻ t, f Y t) ≤
      CycleRate.total a T 6 U Q n S L η k * ENNReal.ofReal (fee G J H Q) *
        ENNReal.ofReal ((n:ℝ)^(-1+M+2*A+2*τ)) := by
  have dp : 0 < d := by linarith [data.dp]
  have hi : d ≤ 2 := by linarith [data.ds]
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le floor
  let b := amount n G J H A d q (tolerance n M τ)
  have bn : 0 ≤ b := rate_nn nn gn jp hp dp floor M τ A
  let k₀ := CycleRate.witness h F i j l K 6 (d/2) (16*J*max p (d*tolerance n M τ))
    (J*(q+tolerance n M τ))
  have one (Y : Config I) : (∫⁻ t, f Y t) ≤ ENNReal.ofReal b * k₀ Y :=
    spreadone np wp gn hp qp gap (mass Y) (density Y) (hit Y)
  have bill := CycleRate.tree h i j l data ct m j₀ nn r₀ l₀ cp me fin fits
  unfold integrate at bill ⊢
  refine (lintegral_mono one).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl bill).trans ?_
  have f₀ : 0 ≤ fee G J H Q := by unfold fee;positivity [fp jp]
  rw [mul_left_comm (ENNReal.ofReal b),mul_assoc,←ENNReal.ofReal_mul bn,
    ←ENNReal.ofReal_mul f₀]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (rate nn mn an tn dp hi gn hp jp floor cap))

end
end CoulombR12.SpreadIntegral
