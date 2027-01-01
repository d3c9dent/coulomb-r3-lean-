import CoulombR12.Dates.Good

/-! Consequences of admissibility for the chosen slot, including the outer prescription, recent window and the physical scale at each non-block time. -/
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

def strong (B : VlasovBackground) (u : Settings) (r : Coordinates.Range) (J : Pins.Request n)
    (e : LocalEdge P) :=
  P.N^(7/10:ℝ) < mass B u e ∨ P.N^(-(Scales.params r J.slot).chi) ≤ angle e

structure Reading (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (e : LocalEdge P) (J : Pins.Request n) (d M t : ℝ) : Prop where
  time : t ∈ domain u e
  point : Pins.scaleAt e t ≤ P.N^(-1/2+d) * (mass B u e)^(-1/2:ℝ)
  usual : centred B u e → t ∈ band e (P.N^d)
  fixed : centred B u e → strong B u r J e → t ∈ band e M
  recentTime : recent B u (Scales.params r J.slot) e → t ∈ neighbourhood B u e

variable {τ : Pins.Times n} (t₀ : τ ∈ admitted B u r f H k b₀ d M Z J hn)
    (m₁ : j ∈ H.edgeSet)

include h in
lemma downgrade (a : strong B u r J e) : acute B u r.p e := by
  apply a.imp_right
  intro x
  have y : (Scales.params r J.slot).nu ≤ r.p.nu := ((Scales.mono r).antitone (Nat.zero_le _)).trans_eq (Scales.start r)
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith [h.n₃]) (by
    unfold LocalTestParams.chi; linarith)) x

include m₁ t₀ in
theorem anchor (pair : block B u r J.slot (f j)) : τ j = 0 := by
  have a := t₀.1 _ m₁
  rw [choices,ite_eq_left pair.1,ite_eq_left pair] at a
  exact a

include m₁ t₀ in
theorem other (off : ¬marked B u.ψ (f j)) :
    τ j ∈ allowed B u r.p d M (f j) (j ∈ J.prescribed) (governed B u r.p f H k J j)
      (J.target j) := by
  have a := t₀.1 _ m₁
  rwa [choices,ite_eq_right off] at a

include m₁ t₀ req in
theorem target_time (pr : j ∈ J.prescribed) : τ j ∈ J.target j := by
  have a := (other t₀ m₁ (req.targets _ m₁ pr).1).1.1
  rwa [ite_eq_left pr] at a

include m₁ t₀ in
theorem interquartile (off : ¬marked B u.ψ (f j)) (sy : governed B u r.p f H k J j)
    (sub : j ∈ J.prescribed → J.target j ⊆ middle B u (f j)) : τ j ∈ middle B u (f j) := by
  have a := (other t₀ m₁ off).1.1
  by_cases pr : j ∈ J.prescribed
  · rw [ite_eq_left pr] at a
    exact sub pr a
  rwa [ite_eq_right pr,ite_eq_left sy] at a

include m₁ t₀ s in
theorem reading (out : ¬block B u r J.slot (f j)) : Reading B u r (f j) J d M (τ j) := by
  by_cases tag : marked B u.ψ (f j)
  · have a := t₀.1 _ m₁
    rw [choices,ite_eq_left tag,ite_eq_right out] at a
    refine ⟨a.1.2,le_of_not_gt a.2,fun co => ?_,fun _ _ => a.1.1,fun y => ?_⟩
    · obtain ⟨F,q,_⟩ := s.cert _ co.1
      have w : 0 ≤ duration (f j) := by
        rw [←width_eq F q,Profile.h]
        exact div_nonneg F.p_pos.le F.hQ.le
      exact le_trans a.1.1 (mul_le_mul_of_nonneg_right s.span w)
    exact False.elim (y.1 (s.marks _ tag))
  have a := other t₀ m₁ tag
  have g := good a.2
  refine ⟨g.1,g.2.1,g.2.2.1,fun co hard => ?_,g.2.2.2⟩
  have x := a.1.2
  have y : precise B u r.p (f j) (j ∈ J.prescribed) :=
    ⟨co,Or.inr (downgrade s.setup hard)⟩
  rwa [ite_eq_left y] at x

end
end CoulombR12.Dates
