import CoulombR12.Scales.Steps
import CoulombR12.Extraction.Modes

/-! The slot for a retained graph is chosen by marked heights. A height exactly on the lower cutoff belongs to the paired class. -/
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

open Angles
def level (N : ℝ) (r : Coordinates.Range) (i : ℕ) := N^(4*Scales.levels r i)

def Gap (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (i : ℕ) :=
  ∀ j ∈ H.edgeSet, marked B u.ψ (f j) →
    primary (f j) ≤ level P.N r (i+1) ∨ level P.N r i < primary (f j)

def block (B : VlasovBackground) (u : Settings) (r : Coordinates.Range) (i : ℕ)
    (e : LocalEdge P) := marked B u.ψ e ∧ primary e ≤ level P.N r (i+1)

include chosen in
theorem few : (H.edgeSet ∩ (flags B u.ψ f : Set (Sym2 (Fin n)))).ncard < r.g := by
  obtain ⟨X,v,rfl⟩ := (Pins.underlying_iff _ _).mp chosen
  exact Pins.distinguished_small X v.2.1

include chosen in
theorem gap (s : Pins.Slots r.g (Scales.levels r) d) (np : 1 ≤ P.N) :
    ∃ i ≤ r.g, Gap B u r f H i := by
  by_contra! bad
  have hit (i : ℕ) (hi : i < r.g+1) :
      ∃ j ∈ H.edgeSet, marked B u.ψ (f j) ∧
        level P.N r (i+1) < primary (f j) ∧ primary (f j) ≤ level P.N r i := by
    have b := bad i (by omega)
    unfold Gap at b
    push Not at b
    exact b
  have _ : Nonempty (Sym2 (Fin n)) := ⟨(hit 0 (by omega)).choose⟩
  choose! pick mem tag lo hi using hit
  let S := H.edgeSet ∩ (flags B u.ψ f : Set (Sym2 (Fin n)))
  have anti (i j : ℕ) (ij : i < j) (hj : j < r.g+1) :
      primary (f (pick j)) < primary (f (pick i)) := by
    exact (hi j hj).trans_lt ((Real.rpow_le_rpow_of_exponent_le np
      (mul_le_mul_of_nonneg_left (s.le (show i+1 ≤ j by omega) hj.le)
        (by norm_num : (0:ℝ) ≤ 4))).trans_lt (lo i (by omega)))
  have card : (Finset.range (r.g+1)).card ≤ (Set.toFinite S).toFinset.card := by
    apply Finset.card_le_card_of_injOn pick
    · intro i m
      have a := Finset.mem_range.mp m
      exact (Set.Finite.mem_toFinset _).mpr ⟨mem i a,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa using H.edgeSet_subset (mem i a),tag i a⟩⟩
    intro i vi j vj eq
    rcases lt_trichotomy i j with lt|r|gt
    · exact False.elim ((anti _ _ lt (Finset.mem_range.mp vj)).ne
        (congrArg (fun w => primary (f w)) eq.symm))
    · exact r
    exact False.elim ((anti _ _ gt (Finset.mem_range.mp vi)).ne
      (congrArg (fun w => primary (f w)) eq))
  rw [Finset.card_range,←Set.ncard_eq_toFinset_card] at card
  exact (not_le.mpr (few chosen)) ((Nat.le_succ _).trans card)

end
end CoulombR12.Extraction
