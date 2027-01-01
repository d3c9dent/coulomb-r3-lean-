import CoulombR12.Centres.Both
import CoulombR12.Route.Rates

/-! One exterior mark, including all its repeated cells, fits in a prescribed artificial bin. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {u : LocalEdge P} {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph

def allowance (D : Calibration B) (A : Settings) (N : ℝ) :=
  massC D * (N^(200*A.ψ))^(Pruning.cells B+1)

structure Price (D : Calibration B) (A : Settings) (N : ℝ) : Prop where
  ln : 1 ≤ Real.log N
  peak : (A.A/D.lower)*Real.log N*N^(100*A.ψ) ≤ N^(200*A.ψ)
  pay : 2/A.A * allowance D A N ≤ N^(inflation B A.ψ)

theorem eventually_price (D : Calibration B) (A : Settings) :
    ∀ᶠ n : ℕ in atTop, Price D A n := by
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
  have gap : 200*A.ψ * ((Pruning.cells B:ℝ)+1) < inflation B A.ψ := by
    unfold inflation
    change _ < 100*((Pruning.cells B:ℝ)+1)*(100*A.ψ)
    nlinarith [A.pp,Nat.cast_nonneg (α:=ℝ) (Pruning.cells B)]
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Route.absorb (A.A/D.lower) 1 (by positivity [A.ap,D.lp])
      (show 100*A.ψ < 200*A.ψ by linarith [A.pp]),
    Route.constants (2/A.A*massC D) (by positivity [A.ap,mass_pos D]) gap,eventually_ge_atTop 0]
    with N l a b j
  rw [Real.rpow_one] at a
  refine ⟨l,a,?_⟩
  rw [allowance,← Real.rpow_mul_natCast j,←mul_assoc]
  push_cast
  exact b

variable (x : Dates.Ready D A w.p Λ d M P) (y : Dates.Ready D A w.p Λ d M Q)
    (price : Price D A n)

include price x in
theorem cap (a : Marks.marked B A.ψ u) : primary u ≤ (n:ℝ)^(200*A.ψ) := by
  have i := x.setup.pos u
  let := (x.setup.omega B A u).finite
  have h := (Outer.root_mass A x.setup (x.cert _ (x.marks _ a))).trans
    (measureReal_mono (subset_univ _))
  have q := (mul_le_mul_of_nonneg_left h i.le).trans (x.test.marked_bound a).1
  apply le_trans _ price.peak
  rw [← x.size]
  have l := log_pos_of_three_le x.setup.n₃
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (by positivity [A.ap,D.lp]))
  exact le_of_eq (by have := A.ap; have := D.lp; field_simp)

include price x in
theorem bin (a : Marks.marked B A.ψ u) (hn : 3 ≤ n) (j : Fin (blockCount n)) :
    allowance D A n ≤ A.A * Real.log n *
      (Graph.law B A u P.t₁).real (Graph.bin B.T (by exact_mod_cast hn : 3 ≤ (n:ℝ)) j) := by
  have z (N : ℝ) (p : N = P.N) (hn : 3 ≤ N) (j : Fin (blockCount N)) :
      (Graph.law B A u P.t₁).real (Graph.bin B.T hn j) = Graph.budget B A.ψ u / (blockCount N:ℝ) := by
    subst N
    exact x.setup.stamp a P.t₁ j
  rw [z _ x.size.symm (by exact_mod_cast hn) j]
  have b : (blockCount (n:ℝ):ℝ) ≤ 2*Real.log n := by
    unfold blockCount
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans price.ln),price.ln]
  have n₁ := zero_lt_one.trans_le price.ln
  have nj : 0 < (blockCount (n:ℝ):ℝ) :=
    n₁.trans_le (Nat.le_ceil _)
  have h : (n:ℝ)^(inflation B A.ψ) ≤ Graph.budget B A.ψ u := by
    rw [← x.size,Graph.budget]
    exact le_div_self (Real.rpow_nonneg P.hN.le _) (x.setup.pos u) (min_le_left ..)
  have c := (price.pay.trans h)
  have p : 0 ≤ allowance D A n := by unfold allowance; positivity [mass_pos D]
  rw [← mul_div_assoc,le_div_iff₀ nj]
  refine (mul_le_mul_of_nonneg_left b p).trans ?_
  exact le_trans (le_of_eq (by have := A.ap; field_simp))
    (mul_le_mul_of_nonneg_left c (show 0 ≤ A.A * Real.log n by positivity [A.ap]))

end
end CoulombR12.Centres
