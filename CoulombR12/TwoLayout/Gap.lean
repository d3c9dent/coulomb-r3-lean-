import CoulombR12.TwoLayout.Lag
import CoulombR12.CycleDates.Gap

/-! The low-weight gap and the ordered pair, on each individual time event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoLayout
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
variable {n k : ℕ} {a σ E H d μ M Q R δ t ℓ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G B D : SimpleGraph V} {x y i j : V} {e : Sym2 V}
    {u : V → Fin n} {L : V → ℝ → PhasePoint}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {h : History F w A n μ}
    {b : Deck B I E} {Z : V → PhasePoint} {τ : Sym2 V → ℝ}

open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select)
variable {U : Full n} {r : Route w U}
    {p₀ : Seat r} {c : Pick r} {m : Mount r}

variable {h₀ : History F w A n μ₀} {cal : Calibration F.base}
    {t₀ : Pins.Times n} {ν : ℝ}

lemma inside {v : r.J.verts × r.J.verts} (l : loose r v) :
    side r v ∈ (Seeds.graphOf r).edgeSet :=
  show (r.J.map U.hom).Adj (code r v.1) (code r v.2) from ⟨_,_,l.1,rfl,rfl⟩

def index {v : r.J.verts × r.J.verts} (l : loose r v) : ↥(eligible r) :=
  ⟨side r v,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr l.mem,mt (FirstEquality.mem_retained _).mp l.out⟩,
      (Set.Finite.mem_toFinset _).mpr (inside l)⟩⟩

lemma orientation {v : r.J.verts × r.J.verts} (l : loose r v) :
    arc (index l) = s(v.1,v.2) :=
  Spread.injectE r.J (code_link (index l))

def width (c : Pick r) (t₀ : Pins.Times n) :=
  spread r t₀ (tips (c 0))

lemma choose (rk : 2 ≤ graphNullity r.J.coe) {v : r.J.verts × r.J.verts}
    (loose₀ : loose r v) (q : ℓ ≤ spread r t₀ v) :
    ∃ c : Pick r, ℓ ≤ width c t₀ := by
  obtain ⟨c,e⟩ := TwoWeights.extend rk (index loose₀)
  refine ⟨c,?_⟩
  change ℓ ≤ Spread.width r.twigs (localTime r t₀) (arc (c 0))
  rw [e,orientation]
  exact q

lemma delay (z : TwoWeights.Source h₀ r cal d M)
    (o : h₀.o = none) (host : h₀.G = Seeds.graphOf r)
    {v : r.J.verts × r.J.verts} (l : loose r v)
    (t : (n:ℝ)^(-(2*ν)) ≤ 3*w.g*spread r t₀ v*
      Graph.sums F.base A (labels h₀.hn h₀.hc) h₀.P.t₁ (side r v)) :
    TwoIntegral.delay n (3*w.g) ν ≤ spread r t₀ v := by
  have p := TwoSheet.count_pos h₀
  have a := h₀.mode.1 (side r v) (host.symm ▸ inside l) (by rw [o];simp)
  rw [z.same (inside l)] at t
  have q : 0 ≤ spread r t₀ v := width_nn ..
  have b : (n:ℝ)^(-(2*ν)) ≤ 3*w.g*spread r t₀ v*(n:ℝ)^μ₀ :=
    t.trans (mul_le_mul_of_nonneg_left a (by positivity))
  have g : 0 < (w.g:ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt r.small)
  rw [TwoIntegral.delay,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos p μ₀)
  rw [←Real.rpow_add p,show -μ₀-2*ν+μ₀ = -(2*ν) by ring,mul_comm (spread r t₀ v)]
  exact b

/-- Fundgap is applied at the physical weights, before the omitted
clocks are forgotten. -/
lemma pair (z : TwoWeights.Source h₀ r cal d M)
    (o : h₀.o = none) (host : h₀.G = Seeds.graphOf r)
    (rk : 2 ≤ graphNullity r.J.coe) {E : Finset (Sym2 (Fin n))} {Δ : ℝ}
    {e₀ f₀ : Sym2 (Fin n)} (cy : loopSet ⊤ E) (sub : (↑E : Set _) ⊆ (Seeds.graphOf r).edgeSet)
    (ne : E.Nonempty) (test : (n:ℝ)^(-(2*ν)) ≤ Δ *
      cycleMinWeight (Graph.sums F.base A (labels h₀.hn h₀.hc) h₀.P.t₁) E ne)
    (m : e₀ ∈ E) (l : f₀ ∈ E) (sep : Δ / 3 ≤ t₀ f₀ - t₀ e₀) :
    ∃ c : Pick r, TwoIntegral.delay n (3*w.g) ν ≤ width c t₀ := by
  obtain ⟨v,v₀,_,_,t⟩ := CycleDates.gap cy sub ne test
    (fun e _ => z.schedule.setup.total_pos F.base A _ ⟨z.schedule.date.le,le_rfl⟩)
    (Real.rpow_pos_of_pos (TwoSheet.count_pos h₀) _) m l sep
  exact choose rk v₀ (delay z o host v₀ t)

end
end CoulombR12.TwoLayout
