import CoulombR12.Extraction.Exact

/-! Selection with R12 graph laws and post-selection replacement under the new time measures. Both modes and all exception lists are covered. -/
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

def Pay (r : Coordinates.Range) (B : VlasovBackground) (u : Settings) (ε D Z t : ℝ)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (I : Full n) (a₀ s₀ : ℕ → ℝ)
    (E : Sym2 (Fin n) → Set ℝ) (cost : ℝ) :=
  Replaced (times B u f t) E B.T (by exact_mod_cast hn : 3 ≤ (n:ℝ)) Z cost
    ((n:ℝ)^u.ζ) (sums B u f t) (flags B u.ψ f) a₀ (pool r B u ε D Z t hn f I s₀)

def Selects (r : Coordinates.Range) (ε d D Z : ℝ) (k n : ℕ) :=
  ∀ {P : GroupSystem n} {B : VlasovBackground} {u : Settings} {t : ℝ}
    {hn : 3 ≤ n} {f : Sym2 (Fin n) → LocalEdge P} {E : Sym2 (Fin n) → Set ℝ},
    Stage B u r D Z t hn f → Exclusions B u t d f E →
    ∀ (I : Full n) (a₀ s₀ : ℕ → ℝ), aim r B u D Z t hn f k I a₀ s₀ →
      Pay r B u ε D Z t hn f I a₀ s₀ E (target r B u D Z t hn f I a₀)

theorem select (r : Coordinates.Range) (gaps : Gaps r) (k : ℕ)
    (ep : 0 < ε) (es : ε < r.α/10) (dp : 0 < d) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D < selectionCut29 ε →
      ∀ᶠ n : ℕ in atTop, Selects r ε d D Z k n := by
  filter_upwards [mixed_exact r.hk r.hd (r.hd'.trans r.hu) r.ha ep es k dp
    r.ar gaps] with Z q D l s
  obtain ⟨D',_,ge,go⟩ := q
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (go D l (s.trans_le ge))]
    with n p P B u t hn f E h v I a₀ s₀ mode
  let _ : ∀ j, IsFiniteMeasure (times B u f t j) := fun j => h.setup.finite B u (f j) t
  have hm (j) : (times B u f t j).real univ = sums B u f t j :=
    h.setup.actual B u (f j) h.date
  exact p (by exact_mod_cast hn : 3 ≤ (n:ℝ)) B.T B.hT _ (ambient B u.ψ f) u.ζ (times B u f t) E
    v.meas (fun j _ => (hm j).symm ▸ h.setup.total_pos B u (f j) h.date) v.rare
    (sums B u f t) (Graph.stamps B u hn f t) (fun j _ => hm j) (fun _ _ _ => rfl)
    h.bound I a₀ s₀ mode

end
end CoulombR12.Extraction
