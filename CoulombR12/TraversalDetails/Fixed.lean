import CoulombR12.TraversalDetails.Traverse

/-! A polynomial root factor and bounded cost per node for a fixed tree, and accuracy on all members of one record class. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TraversalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}
open TreeRecords
variable {M : TestGroup k → Prop} {T T' : DyadicTree}

theorem fixed (B : VlasovBackground) (f : Fin k → ℕ) (hk : 0 < k)
    (np : 1 ≤ N) (nb : N⁻¹ ≤ b) (sn : 0 ≤ s) (cp : 0 ≤ C) (du : δ ≤ 1)
    (T : DyadicTree) :
    ∃ W : Finset (Logbook k), (W.card:ℝ) ≤
      initial k B.C0 N * (choices k C B.L0)^(4*T.leaves-3) ∧
    ∀ X, IsNetGroup B.E B.L0 B.C0 B.Emax b N s f X → legal s N δ C X T 0 0 →
      logbook s N b X T 0 0 ∈ W := by
  have pn := zero_lt_one.trans_le np
  have bp := (inv_pos.mpr pn).trans_le nb
  let M := family B s N b δ C f T 0 0
  have fst : Fits M (fun X => entry X s N b 0 0) (initial k B.C0 N) := by
    simp only [entry,show dyadicLeft s 0 0 = 0 by simp [dyadicLeft] ]
    exact root_cells (le_max_right _ _) nb np (fun _ h => h.1)
  obtain ⟨U,u,g⟩ := enter (traverse hk pn bp sn cp du T 0 0) (fun X (h : M X) => h) fst
  have e : passes T = 4*T.leaves-3 := by have := pass_count T; omega
  rw [e] at u
  exact ⟨U,u,fun X x y => g X ⟨x,y⟩⟩

theorem matching (hk : 0 < k) (hn : 0 < N) (bp : 0 < b) (sn : 0 ≤ s)
    (cp : 0 ≤ C) (du : δ ≤ 1)
    (x : IsNetGroup B.E B.L0 B.C0 B.Emax b N s f X)
    (y : IsNetGroup B.E B.L0 B.C0 B.Emax b N s f Y)
    (a : legal s N δ C X T m j) (b' : legal s N δ C Y T m j)
    (same : logbook s N b X T m j = logbook s N b Y T m j)
    (ht : t ∈ dyadInterval s m j) :
    ∀ i, ‖X.x i t - Y.x i t‖ ≤ stability k C B.L0*δ*b ∧
      ‖X.v i t-Y.v i t‖ ≤ stability k C B.L0*b := by
  induction T generalizing m j with
  | leaf =>
    simp only [legal] at a b'
    simp only [logbook,Logbook.single.injEq] at same
    have len : dyadicRight s m j - dyadicLeft s m j ≤ grid s N m := by
      rw [dyadic_length]
      exact le_max_left ..
    have e := stable hk x y (grid_pos s hn m) a.1 b'.1 a.2.2 b'.2.2 cp bp
      (a.2.1.trans du) (dyadicLeft_le_right sn m j) len same.1 t ht
    intro i
    obtain ⟨xx,v,_⟩ := e.2 i
    exact ⟨xx.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left a.2.1 (stability_pos _ _ _).le) bp.le),v⟩
  | node l r hl hr =>
    simp only [legal] at a b'
    simp only [logbook,Logbook.split.injEq] at same
    rcases descend ht with h | h
    · exact hl a.1 b'.1 same.2.1 h
    · exact hr a.2 b'.2 same.2.2.1 h

end
end CoulombR12.TraversalDetails
