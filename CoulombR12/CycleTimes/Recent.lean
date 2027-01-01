import CoulombR12.CycleTimes.Basic

/-! Central deciles in the recent nonisolated case, using only the physical pulse law and the two duration bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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

open Repeat

def RecentWindow (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  ∃ z ∈ Icc (-u.Tbar) B.T,
    (physical B u e).real {t | P.N^(-(3/100:ℝ)) < |t-z|} ≤ P.N^(-(1/1000:ℝ)) ∧
    Outer.decile B u e ⊆ Icc (z-P.N^(-(3/100:ℝ))) (z+P.N^(-(3/100:ℝ)))

/-- The length and tail here do not require any first-stop or graph selection condition. -/
theorem window (B : VlasovBackground) (u : Settings) (p : LocalTestParams) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P),
      N₀ ≤ P.N → P.t₀ = 0 → P.t₁ ≤ B.T →
      P.N ^ (-p.a/2) < (e.dStar u.Tbar).real univ →
      e.outsideMass B.T u.Tbar u.A ≤ P.N^(-(1/1000:ℝ)) →
      RecentWindow B u e := by
  have ha := u.ap
  have ex : 0 < 1/1000-p.a/2 := by rw [p.a_eq]; have hh := p.hlam_lt; norm_num at hh; linarith
  obtain ⟨N₀,h⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℝ)).and
    (eventually_log_lt_power ex (show 0 < 10*u.A by positivity)))
  refine ⟨N₀,?_⟩
  intro k P e hn h0 hs hd ho
  obtain ⟨n3,b⟩ := h P.N hn
  have law := omega_law e h0 B.hT u.tp u.ap n3
  have l := log_pos_of_three_le n3
  have hp := P.hN
  let _ := law.finite
  let _ := law.null
  have hb := hd.trans_le (dstar_le e h0 B.hT u.tp u.ap n3 hs)
  have v := mul_lt_mul_of_pos_right b (Real.rpow_pos_of_pos hp (-(1/1000:ℝ)))
  rw [← Real.rpow_add hp,show (1/1000-p.a/2)+ -(1/1000:ℝ) = -p.a/2 by ring] at v
  have frac : P.N^(-(1/1000:ℝ)) < (e.omega B.T u.Tbar u.A).real univ / 10 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ u.A*Real.log P.N by positivity)
    linarith
  let μ := e.omega B.T u.Tbar u.A
  let d := P.N^(-(3/100:ℝ))
  have dp : 0 ≤ d := by unfold d; positivity
  have ab : -u.Tbar ≤ B.T := by linarith [u.tp,B.hT]
  obtain ⟨z,hz,eq⟩ := PrefixMass.attained μ dp ab P.t₁
  have endr := PrefixMass.Rend e B.T u.Tbar u.A (h0 ▸ P.ht)
  unfold PrefixMass.Rt at endr
  have r : PrefixMass.mass μ (PrefixMass.tailSet d z) P.t₁ ≤ P.N^(-(1/1000:ℝ)) :=
    eq.ge.trans (endr.le.trans ho)
  rw [show PrefixMass.mass μ _ P.t₁ = μ.real (PrefixMass.tailSet d z)
    from PrefixMass.Wend e B.T u.Tbar u.A (h0 ▸ P.ht) _] at r
  exact ⟨z,hz,r,law.central (r.trans_lt frac)⟩

end
end CoulombR12.CycleTimes
