import CoulombR12.Dates.Reading
import CoulombR12.Dates.Stopped

/-! Both graph selection modes at an actual first stop. The choices of B, c and fixed window precede n. All prescriptions and slot choices are uniform. -/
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
variable {J : Pins.Request n} {j : Sym2 (Fin n)} {b₀ : ℕ}
    (s : Ready cal u r.p Λ d M P) (z : Changes cal u r.p d P.N)
    (req : Valid B u r f H b₀ J)
    (chosen : H ∈ Pins.underlying (pool r B u ε D Z P.t₁ hn f I s₀))

variable (sl : Slots r Λ d)
open Monitor
open CoulombR3.Section4.Marginal (Free)
variable {F₀ : FlowData a T} {w₀ : Targets} {x : Free n}
    {cal₀ : Calibration F₀.base}

structure Both (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (f : Sym2 (Fin n) → LocalEdge P) (hn : 3 ≤ n) (k : ℕ) (d M ε D Z : ℝ) : Prop where
  equality : ∀ g < 5*r.K, Graph.rank B u D Z hn f g P.t₁ = boundAt r n g →
    GoodTimes B u r f hn ⊥ (plain29 g) (Extraction.simple r n) d M ε D Z (boundAt r n g)
  seed : ∀ I : Full n, Seed B u r k P.t₁ f I →
    (n:ℝ)^(-3:ℝ) ≤ (n:ℝ)^(-ε)*massOf B u P.t₁ f I ∧
    GoodTimes B u r f hn I (tilt29 n r.α (index B u f I)) (specified r n)
      d M ε D Z ((n:ℝ)^(-ε)*massOf B u P.t₁ f I)

include s z sl in
theorem both (st : Stage B u r D Z P.t₁ hn f) (sel : Selects r ε d D Z k n)
    (levels : Levels r ε D Z k n) : Both B u r f hn k d M ε D Z := by
  have ex := s.toSchedule.admissible f
  exact ⟨fun _ q a => goodtimes s z sl st (Extraction.plain st ex sel q a),
    fun _ q => ⟨(levels st q).1,goodtimes s z sl st (seeded st ex sel q levels)⟩⟩

theorem Slots.less (v : Slots r Λ d) : d < r.p.nu :=
  (v.sizes.d_lt (Nat.zero_le _)).trans_eq (Scales.start r)

theorem Slots.member (v : Slots r Λ d) : r.p.nu ∈ Λ := (Scales.start r) ▸ v.all _ (Nat.zero_le _)

theorem lemma_goodtimes (F₀ : FlowData a T) (u : Settings) (bar : a = u.Tbar) (bt : u.Tbar ≤ 1)
    (r : Coordinates.Range) (delta : r.δ' ≤ r.p.deltaStar) (gaps : Gaps r)
    {cal₀ : Calibration F₀.base} (supply : cal₀.Supply.{0} r.β) (tol : u.ε = cal₀.tol)
    (tiny : u.ψ < 1/1000) (fine : r.p.nu < u.ψ/10^8) (g : r.γ < u.ψ/2)
    (sl : Slots r Λ d) (k : ℕ) (ep : 0 < ε) (es : ε < r.α/10) (el : ε < 1) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D < selectionCut29 ε →
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Terminal r D Z n →
      ∀ {P : GroupSystem n} {w₀ : Targets} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n},
        Stopped F₀ r u D Z Λ w₀ hn hc x →
        Graph.Start F₀.base r r.c u.ψ (trial F₀.extended n) x.val →
        Ready cal₀ u r.p Λ d M P ∧
        Both F₀.base u r (labels hn hc) hn k d M ε D Z := by
  filter_upwards [Extraction.select r gaps k ep es sl.sizes.1,Extraction.levels r ep el k]
    with Z sel lev D dp ds
  obtain ⟨_,_,_,_,w⟩ := stopped F₀ u bar bt r delta supply tol tiny fine g
    sl.support sl.member sl.sizes.1 sl.less D Z
  filter_upwards [w] with M b
  filter_upwards [b,sel D dp ds,lev D dp,changes cal₀ u r.p
    (by linarith [u.pp]) sl.less.le] with n q h l c term P w₀ hn hc x stop launch
  obtain ⟨_,s,v⟩ := q term stop launch
  exact ⟨s,both s (by rw [s.size];exact c) sl v h l⟩

end
end CoulombR12.Dates
