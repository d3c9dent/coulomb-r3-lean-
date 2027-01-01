import CoulombR12.Extraction.Choose
import CoulombR3.Section3.PlainStopping

/-! Exact normalizations in the two branches, including eq:seedlower. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Extraction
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
  Sync.size

variable (h : Stage B u r D Z t hn f) (ex : Exclusions B u t d f E)
    (chosen : H ∈ Pins.underlying (pool r B u ε D Z t hn f I s₀))

variable (p : Selects r ε d D Z k n)

def simple (r : Coordinates.Range) (n : ℕ) (_ : ℕ) := (n:ℝ)^(-4/(r.K:ℝ))
def specified (r : Coordinates.Range) (n : ℕ) (_ : ℕ) := (n:ℝ)^(-4*r.α)

def massOf (B : VlasovBackground) (u : Settings) (t : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (I : Full n) :=
  capFactor ((n:ℝ)^u.ζ) (sums B u f t) I * ∏ e ∈ (Set.toFinite I.edgeSet).toFinset, sums B u f t e

def index (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (I : Full n) := seedRank29 (flags B u.ψ f) I

structure Seed (B : VlasovBackground) (u : Settings) (r : Coordinates.Range) (k : ℕ)
    (t : ℝ) (f : Sym2 (Fin n) → LocalEdge P) (I : Full n) : Prop where
  conn : I.Connected
  size : I.edgeSet.ncard ≤ k
  rank : index B u f I ≤ r.R
  mass : (n:ℝ)^(-2:ℝ) ≤ massOf B u t f I

def Levels (r : Coordinates.Range) (ε D Z : ℝ) (k n : ℕ) :=
  ∀ {P : GroupSystem n} {B : VlasovBackground} {u : Settings} {t : ℝ}
    {hn : 3 ≤ n} {f : Sym2 (Fin n) → LocalEdge P} {I : Full n},
    Stage B u r D Z t hn f → Seed B u r k t f I →
    (n:ℝ)^(-3:ℝ) ≤ (n:ℝ)^(-ε)*massOf B u t f I ∧
    (n:ℝ)^(-ε)*massOf B u t f I ≤
      target r B u D Z t hn f I (tilt29 n r.α (index B u f I))

theorem levels (r : Coordinates.Range) (ep : 0 < ε) (es : ε < 1) (k : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, Levels r ε D Z k n := by
  filter_upwards [seed_lower29 ep es k] with Z q D dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (q D dp)] with n y P B u t hn f I v s
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact y (flags B u.ψ f) I s.conn s.size r.R s.rank r.α _ (Real.rpow_pos_of_pos np u.ζ)
    (sums B u f t) (Graph.stamps B u hn f t) (fun _ _ => measureReal_nonneg)
    (fun j => v.setup.sum_stamps B u (f j) v.date _) s.mass

include p h ex in
theorem plain (g₀ : g < 5*r.K)
    (eq : Graph.rank B u D Z hn f g t = boundAt r n g) :
    Pay r B u ε D Z t hn f ⊥ (plain29 g) (simple r n) E (boundAt r n g) := by
  have b := (FirstEquality.first_limit r g₀).2
  have y := p h ex ⊥ (plain29 g) (simple r n) (.inl ⟨g,b,rfl,eq,rfl,rfl⟩)
  have e : target r B u D Z t hn f ⊥ (plain29 g) = boundAt r n g :=
    (plain_z29 _ _ _ _ b).trans eq
  rwa [e] at y

include p h ex in
theorem seeded (s : Seed B u r k t f I) (lev : Levels r ε D Z k n) :
    Pay r B u ε D Z t hn f I (tilt29 n r.α (index B u f I)) (specified r n)
      E ((n:ℝ)^(-ε)*massOf B u t f I) := by
  have y := p h ex I _ (specified r n)
    (.inr ⟨s.conn,s.size,s.rank,s.mass,rfl,rfl⟩)
  intro b w v Q z
  exact (div_le_div_of_nonneg_right (lev h s).2 (by norm_num)).trans (y b w Q z)

end
end CoulombR12.Extraction
