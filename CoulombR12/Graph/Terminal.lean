import CoulombR12.Graph.Ranks

/-! Terminal strictness, small tree products and arm sums, uniformly
over all marks and prefixes. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}
variable {r₀ : Settings} {E : Set ℝ}

open SimpleGraph CoulombR3.Section3 CoulombR3.Section3.FirstEquality Sync
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {Z D₀ : ℝ}
    {f : Sym2 (Fin n) → LocalEdge P} {r : Coordinates.Range}


structure Consequences (r : Coordinates.Range) (B : VlasovBackground) (u : Settings)
    (D Z : ℝ) (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (t : ℝ) : Prop where
  top : ∀ j, 5*r.K ≤ j → j ≤ r.R → rank B u D Z hn f j t < boundAt r n j
  tree : Stop.Trees (sums B u f t) (Stop.treeSize r) ((n:ℝ)^(1+r.δ'))
  arms : ∀ i : Fin n, (∑ H ∈ armFamily29 ⊤ i (Real.log n),
    ∏ e ∈ (Set.toFinite H.edgeSet).toFinset, sums B u f t e) ≤ (n:ℝ)^r.C

def Terminal (r : Coordinates.Range) (D Z : ℝ) (n : ℕ) :=
  ∀ {B : VlasovBackground} {u : Settings} {P : GroupSystem n}
    {hn : 3 ≤ n} {f : Sym2 (Fin n) → LocalEdge P} {t : ℝ}, Setup P → t ∈ Icc 0 P.t₁ →
      controlled r B u D Z hn f t → Consequences r B u D Z hn f t

theorem terminal (r : Coordinates.Range) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → 5+4/D^2 ≤ r.C →
      ∀ᶠ n : ℕ in atTop, Terminal r D Z n := by
  have du := r.hd'.trans r.hu
  filter_upwards [small_tree29 r.hk r.hd du r.hd' (Stop.treeSize r),eventually_gt_atTop 0]
    with Z tree zp
  intro D dp dz c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (tree D dp),
    tendsto_natCast_atTop_atTop.eventually (rooted_arms29 r.hk r.hd du),
    tendsto_natCast_atTop_atTop.eventually (Stop.terminal_five r.R)] with n q p h
  intro B u P hn f t H ht bound
  have old : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have v : ∀ j, 0 ≤ sums B u f t j := fun j => (H.total_pos B u (f j) ht).le
  have w : ∀ j i, 0 ≤ Graph.stamps B u hn f t j i := fun _ _ => measureReal_nonneg
  have y : ∀ j, ∑ i, Graph.stamps B u hn f t j i = sums B u f t j :=
    fun j => H.sum_stamps B u (f j) ht _
  have mp := Real.rpow_pos_of_pos (zero_lt_one.trans_le old) u.ζ
  refine ⟨?_,q (flags B u.ψ f) mp _ v _ w y bound,?_⟩
  · exact h (flags B u.ψ f) mp dp dz zp _ v _ w r.K r.hk
      (by
        have a := first_limit r (g:=5*r.K-1) (by have := r.hk; omega)
        have b := (rank_range29 r.hk r.hd du).2.2
        change 4*r.g ≤ r.R at b
        omega) r.δ bound
  intro i
  exact (p (flags B u.ψ f) (B:=Z) mp dp _ v _ w y bound i).trans
    (Real.rpow_le_rpow_of_exponent_le old c)

theorem first_rank (h : Consequences r B r₀ D Z hn f t) (q : cross r B r₀ D Z hn f t) :
    ∃ j < 5*r.K, j ≤ r.R ∧ boundAt r n j ≤ rank B r₀ D Z hn f j t := by
  obtain ⟨j,hj,x⟩ := q
  exact ⟨j,lt_of_not_ge (fun b => x.not_gt (h.top j b hj)),hj,x⟩

end Passages.Graph
end
end CoulombR12
