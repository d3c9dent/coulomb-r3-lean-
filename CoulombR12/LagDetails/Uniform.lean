import CoulombR12.LagDetails.Physical
import CoulombR12.AngleDetails.Powers

/-! Uniform o(1) for b_e h_e on all physical heavy cyclic edges, together with the clipped product. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LagDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open SimpleGraph
open scoped Interval RealInnerProductSpace
open Passages Marks Graph Angles Individual Dates Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open Moments (clock spread spread_pos quart)
variable {n g k R : ℕ} {N D Z d a t b c α β ψ ε ν L K M γ C δ : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {G : SimpleGraph (Fin n)} {i : Sym2 (Fin n)}

attribute [local irreducible] Sync.size
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Reduction.Blocks
open CycleTimes

theorem highest_level (supply : cal.Supply.{u} β) (tol : u.ε = cal.tol)
    (fine : Mixed.Fine p u.ψ) (pp : ∀ ν ∈ Λ, 0 < ν) (member : p.nu ∈ Λ)
    (gam : γ < u.ψ/2) (cp : 0 ≤ C)
    (toll : 0 ≤ u.κ ∧ 0 ≤ 10*u.a) (hz : 10*p.lam ≤ u.ζ) (hu : u.ζ < 1/100)
    (ap : 0 < a) (ab : a < b) (bp : b < p.lam/10)
    (dp : 0 < δ) (ds : δ < 1/10) (g : ℕ) {η : ℝ} (hη : 0 < η) :
    let k := Sync.size g b
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n},
      Marks.Prefix.{u} cal P β γ u.A C u.Tbar u.ψ Λ p →
      ∀ f : Sym2 (Fin n) → LocalEdge P,
      Stop.Trees (sums B u f P.t₁) k (P.N^(1+δ)) →
      ¬ Sync.Test (· < ·) ⊤ (clock B u ∘ f) (sums B u f P.t₁) k
        (P.N^(-a)) (P.N^b) (P.N^(-(2*a))) →
      (∀ R : ℕ, Lags B u R k f) ∧
      ∀ (G : SimpleGraph (Fin n)) (i : Sym2 (Fin n)),
        i ∈ cyclic (above G (sums B u f P.t₁) (P.N^u.ζ)) →
        level G (sums B u f P.t₁) (P.N^u.ζ) i * duration (f i) < η := by
  intro k
  obtain ⟨M,pm,z⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (lemma_span supply tol fine pp member gam cp)).exists
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have bz : b < u.ζ := by linarith [p.hlam_pos]
  have vanish := (AngleDetails.goes 2 (show 0 < 2*a by positivity)).const_mul (2*spread cal u)
  rw [mul_zero] at vanish
  filter_upwards [cast.eventually (vanish.eventually (gt_mem_nhds hη)),z,cast.eventually (Sync.budget ap
    (show 0 < 2*spread cal u by positivity [spread_pos cal u]) pm),
    cast.eventually ((tendsto_rpow_neg_atTop ap).eventually (gt_mem_nhds (half_pos B.hT)))]
    with n tiny span pay time P x f trees test
  obtain ⟨Ω,inst,S,o,s,H⟩ := x.data
  rw [←H.physical.2.2.2.2.1,show -2*a = -(2*a) by ring] at pay
  rw [←H.physical.2.2.2.2.1] at time
  have c : Choice B u p a b δ k f := ⟨ap,bz,by linarith [p.hlam_pos],toll,
    enough g (ap.trans ab) bz hu ds,by linarith,time,trees,test⟩
  refine ⟨fun R => physical (span x) c R pm pay.1 pay.2,?_⟩
  intro G i hi
  refine (physical_peak (span x) c hi).trans_lt ?_
  rw [mul_assoc]
  rw [←H.physical.2.2.2.2.1] at tiny
  exact tiny

end
end CoulombR12.LagDetails
