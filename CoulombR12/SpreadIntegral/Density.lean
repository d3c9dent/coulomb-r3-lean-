import CoulombR12.CycleVisit.Pay
import CoulombR12.CycleScalar.Direct

/-! Exact density exchange using the fundamental-cycle gap. For a smaller spatial scale keep the literal radius dR and the whole signed window with span between d/2 and 3d. -/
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

theorem inverse (np : 0 < N) (wp : 0 < w)
    (gap : N^(-(2*A)) ≤ 6*G*d*w) :
    w⁻¹*N⁻¹ ≤ 6*G*N^(-1+2*A)*d := by
  have t := CycleScalar.inverse np wp gap
  rw [Real.rpow_add np,Real.rpow_neg np.le,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right t (inv_nonneg.mpr np.le)).trans_eq (by ring)

theorem density (np : 0 < N) (wp : 0 < w) (hp : 0 ≤ H) (pp : 0 < p)
    (qp : 0 < q) (up : 0 < u) (gap : N^(-(2*A)) ≤ 6*G*d*w) :
    H/(N*w*p^3*q) ≤ 6*G*H*N^(-1+2*A)*d*(u/q)*(p^3*u)⁻¹ := by
  calc
    _ = w⁻¹*N⁻¹*(H/(p^3*q)) := by ring
    _ ≤ (6*G*N^(-1+2*A)*d)*(H/(p^3*q)) :=
      mul_le_mul_of_nonneg_right (inverse np wp gap) (by positivity)
    _ = _ := by field_simp

theorem persists (m : Meet h F i j l Y K s (d/2) J E R p q (d*R) (q+R)) :
    1 ≤ ENNReal.ofReal (factor J*(d*R*(q+R))^2) *
      ∫⁻ t, reading h F i j l Y K (d/2) J (d*R) (q+R) t := by
  refine CycleVisit.lower m.up m.vp m.jp ?_
  have vp := m.vp
  have up := m.up
  have b : d*R ≤ d/2*(2*(q+R)) := by nlinarith [m.qp,m.dp]
  have le : d*R/(8*(q+R)) ≤ d/2/2 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [m.dp])
  obtain ⟨t₀,g⟩ := one_side m.live.mem (show 0 ≤ d*R/(8*(q+R)) by positivity)
    (by linarith [m.live.size,m.dp])
  refine ⟨t₀,fun t u => ?_⟩
  obtain ⟨z,f⟩ := g t u
  have e : |t-s| * q ≤ d*R :=
    (mul_le_mul_of_nonneg_left (by linarith [m.rp,m.qp] : q ≤ 8*(q+R)) (abs_nonneg _)).trans
      ((le_div_iff₀ (by positivity)).mp f)
  have uv := b.trans (mul_le_of_le_one_left (by positivity) m.ds)
  exact m.value z (f.trans le) e (persist F m.live.mem z m.ep up vp uv m.large m.near f)

end
end CoulombR12.SpreadIntegral
