import CoulombR12.Dates.Tails

/-! Recent nonisolated window. The ATG first-window lemma depends only on the two durations and the physical pulse law. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
variable {n g k i j m : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I H : Full n}
    {X : Pins.Graphs n} {a₀ s₀ : ℕ → ℝ}
    {E : Sym2 (Fin n) → Set ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size

open Angles Individual Extraction
variable {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {Tbar A₀ C ℓ R Q v w θ γ η c₁ c₂ : ℝ}
    {i j : Fin n} {F : Profile P i j}
    {m₀ : ℕ} {μ : Measure ℝ} {U : Set ℝ}
variable (h : Graph.Setup P)

open Sync
def recent (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (e : LocalEdge P) :=
  ¬Isolated B e u.ε ∧ P.N^(-p.a/2) < (e.dStar u.Tbar).real univ

def location (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  Pins.firstMin (-u.Tbar) B.T (fun z => PrefixMass.mass (physical B u e)
    (PrefixMass.tailSet (P.N^(-(3/100:ℝ))) z) P.t₁)

def neighbourhood (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  Pins.short (P:=P) (location B u e)

def core (B : VlasovBackground) (u : Settings) (e : LocalEdge P) (l r : ℝ) :=
  Icc (edgeQ e B.T u.Tbar u.A P.t₁ l) (edgeQ e B.T u.Tbar u.A P.t₁ r)

structure Nearby (B : VlasovBackground) (u : Settings) (d : ℝ) (e : LocalEdge P) : Prop where
  date : location B u e ∈ Icc (-u.Tbar) B.T
  bound : (physical B u e).real (neighbourhood B u e)ᶜ ≤ P.N^(-(1/1000:ℝ))
  center : core B u e (1/10) (9/10) ⊆ neighbourhood B u e
  rare : (physical B u e).real (neighbourhood B u e)ᶜ ≤ P.N^(-d)*mass B u e/4

def RecentControl (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (d : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n}, Graph.Setup P → P.N = n → P.t₁ ≤ B.T →
    Angles.Local B P u.ε u.Tbar u.A p →
    ∀ e : LocalEdge P, recent B u p e → Nearby B u d e

theorem nearby (F : FlowData a T) (u : Settings) (bar : a = u.Tbar)
    (p : LocalTestParams) (hd : d < p.nu) :
    ∀ᶠ n : ℕ in atTop, RecentControl F.base u p d n := by
  subst a
  let L := Monitor.clock F
  obtain ⟨N₀,go⟩ := Pins.first_window L p u.ap
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Pins.recent_cost p u.ap hd),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N₀)]
    with n cost large P h eq stop test e h₀
  have out := ((test.classes e).resolve_left h₀.1).resolve_left (not_le.mpr h₀.2)
  have m := go e (large.trans_eq eq.symm) h.h0 stop h₀.2 out.2
  have q : (Pins.lawOf L u.A e).real (Pins.recentBand L u.A e)ᶜ ≤ P.N^(-(1/1000:ℝ)) := by
    rw [Pins.late_bad]
    exact m.2.1
  refine ⟨m.1,q,m.2.2,q.trans ?_⟩
  have z := h₀.2.trans_le (dstar_le e h.h0 F.base.hT u.tp u.ap h.n₃ stop)
  rw [eq] at z ⊢
  exact cost _ z

end
end CoulombR12.Dates
