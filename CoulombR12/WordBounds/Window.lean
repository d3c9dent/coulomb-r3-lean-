import CoulombR12.ExteriorBounds.Outside
import CoulombR12.CycleTimes.Theorem

/-! The first minimizing center for a general background. This does not require a density realization or a chosen forest. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

open Dates Marks Individual Extraction
theorem firstWindow (B : VlasovBackground) (u : Settings) (p : LocalTestParams) :
    ∃ N₀ : ℝ, ∀ {k : ℕ} {P : GroupSystem k} (e : LocalEdge P),
      N₀ ≤ P.N → P.t₀ = 0 → P.t₁ ≤ B.T →
      P.N ^ (-p.a/2) < (e.dStar u.Tbar).real univ →
      e.outsideMass B.T u.Tbar u.A ≤ P.N^(-(1/1000:ℝ)) →
      Dates.location B u e ∈ Icc (-u.Tbar) B.T ∧
      (Dates.physical B u e).real (Dates.neighbourhood B u e)ᶜ ≤ P.N^(-(1/1000:ℝ)) ∧
      Dates.core B u e (1/10) (9/10) ⊆ Dates.neighbourhood B u e := by
  have hA := u.ap
  have ex : 0 < 1/1000-p.a/2 := by rw [p.a_eq]; have hh := p.hlam_lt; norm_num at hh; linarith
  obtain ⟨N₀,h⟩ := eventually_atTop.mp ((eventually_ge_atTop (3:ℝ)).and
    (eventually_log_lt_power ex (show 0 < 10*u.A by positivity)))
  refine ⟨N₀,?_⟩
  intro k P e hn h0 hs hd ho
  obtain ⟨n3,b⟩ := h P.N hn
  have law := omega_law e h0 B.hT u.tp hA n3
  have l := log_pos_of_three_le n3
  have hp := P.hN
  let _ := law.finite
  let _ := law.null
  have z' := hd.trans_le (dstar_le e h0 B.hT u.tp hA n3 hs)
  have v := mul_lt_mul_of_pos_right b (Real.rpow_pos_of_pos hp (-(1/1000:ℝ)))
  rw [← Real.rpow_add hp,show (1/1000-p.a/2)+ -(1/1000:ℝ) = -p.a/2 by ring] at v
  have frac : P.N^(-(1/1000:ℝ)) < (e.omega B.T u.Tbar u.A).real univ / 10 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ u.A*Real.log P.N by positivity)
    linarith
  let μ := e.omega B.T u.Tbar u.A
  let d := P.N^(-(3/100:ℝ))
  have dp : 0 ≤ d := by unfold d; positivity
  have ab : -u.Tbar ≤ B.T := by linarith [u.tp,B.hT]
  have c := (PrefixMass.tails μ dp).comp
    (continuous_const.prodMk continuous_id : Continuous (fun z : ℝ => (P.t₁,z)))
  have t := (Pins.firstMin_spec ab c.continuousOn).1
  obtain ⟨z,hz,eq⟩ := PrefixMass.attained μ dp ab P.t₁
  have endr := PrefixMass.Rend e B.T u.Tbar u.A (h0 ▸ P.ht)
  unfold PrefixMass.Rt at endr
  have r : PrefixMass.mass μ (PrefixMass.tailSet d (Dates.location B u e)) P.t₁ ≤
      P.N^(-(1/1000:ℝ)) :=
    (t.2 z hz).trans (eq.ge.trans (endr.le.trans ho))
  rw [show PrefixMass.mass μ _ P.t₁ = μ.real (PrefixMass.tailSet d (Dates.location B u e))
    from PrefixMass.Wend e B.T u.Tbar u.A (h0 ▸ P.ht) _] at r
  refine ⟨t.1,?_,law.central (r.trans_lt frac)⟩
  have eq : (Dates.neighbourhood B u e)ᶜ = PrefixMass.tailSet d (Dates.location B u e) := by
    ext x
    simp only [Dates.neighbourhood,Pins.short,PrefixMass.tailSet,mem_compl_iff,mem_Icc,
      mem_ofPred_eq,← not_le,abs_le,d]
    constructor <;> intro h k <;> apply h <;> constructor <;> linarith [k.1,k.2]
  rw [eq]
  exact r

theorem close (B : VlasovBackground) (u : Settings)
    (p : LocalTestParams) (hd : d < p.nu) :
    ∀ᶠ n : ℕ in atTop, RecentControl B u p d n := by
  obtain ⟨N₀,go⟩ := firstWindow B u p
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Pins.recent_cost p u.ap hd),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N₀)]
    with n cost large P h eq stop test e h₀
  have out := ((test.classes e).resolve_left h₀.1).resolve_left (not_le.mpr h₀.2)
  have m := go e (large.trans_eq eq.symm) h.h0 stop h₀.2 out.2
  have q := m.2.1
  refine ⟨m.1,q,m.2.2,q.trans ?_⟩
  have z := h₀.2.trans_le (dstar_le e h.h0 B.hT u.tp u.ap h.n₃ stop)
  rw [eq] at z ⊢
  exact cost _ z

end
end CoulombR12.WordBounds
