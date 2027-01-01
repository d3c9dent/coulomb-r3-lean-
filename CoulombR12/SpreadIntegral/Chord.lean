import CoulombR12.SpreadIntegral.Density

/-! Bound the integrated normalized omitted-edge law. At fixed measured pins the same comparison integral covers both alternatives at the literal enlarged scales max(p,dR), q+R. -/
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

def amount (N G J H A d q R : ℝ) :=
  factor J*(6*G*H*N^(-1+2*A)*d*((q+R)/q)+(d*R*(q+R))^2)

theorem support (np : 0 < N) (wp : 0 < w) (hp : 0 ≤ H) (qp : 0 < q)
    (gap : N^(-(2*A)) ≤ 6*G*d*w)
    (m : Meet h F i j l Y K s (d/2) J E R p q p (q+R))
    (z : ρ s ≤ ENNReal.ofReal (H/(N*w*p^3*q))) :
    ρ s ≤ ENNReal.ofReal (amount N G J H A d q R) *
      reading h F i j l Y K (d/2) J p (q+R) s := by
  have r := m.rp
  have k : ρ s ≤ ENNReal.ofReal (w⁻¹*N⁻¹)*ENNReal.ofReal (H/(p^3*q)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact z.trans_eq (congrArg _ (by ring))
  refine (m.big le_rfl np wp hp k).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have f := fp m.jp
  unfold amount
  calc
    _ ≤ factor J*H*(6*G*N^(-1+2*A)*d)*((q+R)/q) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inverse np wp gap) (by positivity)) (by positivity)
    _ = factor J*(6*G*H*N^(-1+2*A)*d*((q+R)/q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) f.le

theorem spreadone (np : 0 < N) (wp : 0 < w) (gn : 0 ≤ G)
    (hp : 0 ≤ H) (qp : 0 < q) (gap : N^(-(2*A)) ≤ 6*G*d*w)
    (mass : (∫⁻ t, ρ t) ≤ 1) (density : ∀ t, ρ t ≤ ENNReal.ofReal (H/(N*w*p^3*q)))
    (hit : ∀ t, ρ t ≠ 0 → Meet h F i j l Y K t (d/2) J E R p q (max p (d*R)) (q+R)) :
    (∫⁻ t, ρ t) ≤ ENNReal.ofReal (amount N G J H A d q R) *
      ∫⁻ t, reading h F i j l Y K (d/2) J (max p (d*R)) (q+R) t := by
  rcases le_total (d*R) p with y|y
  · rw [max_eq_left y] at hit ⊢
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun t => by
      by_cases z : ρ t = 0
      · exact z.le.trans bot_le
      exact support np wp hp qp gap (hit t z) (density t)
  rw [max_eq_right y] at hit ⊢
  by_cases e : ∃ t, ρ t ≠ 0
  · obtain ⟨s,hs⟩ := e
    have m := hit s hs
    have f := fp m.jp
    have dp : 0 < d := by linarith [m.dp]
    have rp := m.rp
    refine (mass.trans (persists m)).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) f.le
  push Not at e
  simp [show ρ = 0 from funext e]

end
end CoulombR12.SpreadIntegral
