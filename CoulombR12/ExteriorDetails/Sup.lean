import CoulombR12.ExteriorDetails.Indices

/-! The real-valued stopping factor for the Volterra series, taken only over exterior labels. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m k R n j l : ℕ}
    {M c B L ε N α η σ δ T C : ℝ} {H D : StampedSubgraph G (Fin m)}
    {F : Finset (Sym2 V)} {w : Sym2 V → ℝ}

def upper (r : Rules V) (s : ℝ) (X : Signal V) : ℝ≥0∞ :=
  max 1 (⨆ i, ⨆ (_ : i ∉ r.H.verts), ⨆ t, ⨆ (_ : t ∈ Icc 0 s), X i t)

omit [Fintype V] in
lemma upper_eq {r : Rules V} {s : ℝ} {X : Signal V}
    (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc 0 s, X i t ≤ 1) :
    upper r s X = max 1 (⨆ i, ⨆ t, ⨆ (_ : t ∈ Icc 0 s), X i t) := by
  unfold upper
  apply le_antisymm
  · exact max_le_max le_rfl (iSup_le fun i => iSup_le fun _ =>
      le_iSup (fun i => ⨆ t, ⨆ (_ : t ∈ Icc 0 s), X i t) i)
  refine max_le (le_max_left ..) (iSup_le fun i => iSup_le fun t => iSup_le fun ht => ?_)
  by_cases h : i ∈ r.H.verts
  · exact (inside i h t ht).trans (le_max_left ..)
  refine le_trans ?_ (le_max_right ..)
  exact le_iSup_of_le i (le_iSup_of_le h (le_iSup_of_le t
    (le_iSup (fun _ : t ∈ Icc 0 s => X i t) ht)))

/-- Use the actual supremum over exterior labels in both stopped estimates.
The proof follows the last part of Section3.Exterior.physical_expansion. -/
theorem stopping {r : Rules V} {k : Kernel V} {X : Signal V} {s L : ℝ}
    (eq : equation r k s X) (hs : 0 ≤ s) (su : s ≤ 1)
    (finite : ∀ i, X i s ≠ ⊤) (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1)
    (hl : 0 ≤ L) (kx : ∀ e u, u ∈ Icc (0:ℝ) s → k e u ≤ ENNReal.ofReal L) :
    let Y := (upper r s X).toReal
    upper r s X ≠ ⊤ ∧ 1 ≤ Y ∧ (∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal Y) ∧
      (∀ U : ℝ, 1 ≤ U → (∀ i t, t ∈ Icc (0:ℝ) s →
        (⨆ d, stopped r false k Y d (Exterior.start i) t) ≤ ENNReal.ofReal U) → Y ≤ U) ∧
      returned r k X s ≤ returnCost r k Y s := by
  rw [upper_eq inside]
  obtain ⟨Z,_,z⟩ := signal_bound eq hs finite inside
  let T := max 1 (⨆ i, ⨆ t, ⨆ (_ : t ∈ Icc (0:ℝ) s), X i t)
  have tf : T ≠ ⊤ := ne_of_lt (max_lt (by simp) ((iSup_le fun i => iSup_le fun t =>
    iSup_le fun h => z i t h).trans_lt ENNReal.ofReal_lt_top))
  let Y := T.toReal
  have yp : 1 ≤ Y := by simpa [Y] using ENNReal.toReal_mono tf (show 1 ≤ T from le_max_left ..)
  have xy (i t) (h : t ∈ Icc (0:ℝ) s) : X i t ≤ ENNReal.ofReal Y := by
    unfold Y
    rw [ENNReal.ofReal_toReal tf]
    exact le_trans (le_iSup_of_le i (le_iSup_of_le t (le_iSup (fun _ : t ∈ Icc (0:ℝ) s => X i t) h))) (le_max_right ..)
  have b {d : ℕ} (ret : Bool) (W : FullWalk V d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :=
    stopped_sup eq su (show 0 ≤ Y by linarith) hl kx xy inside ret W t ht
  refine ⟨tf,yp,xy,?_,?_⟩
  · intro U up cost
    have a : T ≤ ENNReal.ofReal U := max_le (by simpa using ENNReal.ofReal_le_ofReal up)
      (iSup_le fun i => iSup_le fun t => iSup_le fun h =>
        (b false (Exterior.start i) t h).trans (cost i t h))
    change T.toReal ≤ U
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ U by linarith)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top a
  · apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    apply Finset.sum_le_sum
    intro i _
    by_cases a : i ∈ r.H.verts
    · simp only [a, ↓reduceIte, ↓reduceDIte]
      apply Finset.sum_le_sum
      intro j _
      by_cases d : j ∈ r.H.verts
      · simp [d]
      simp only [d, ↓reduceIte, ↓reduceDIte]
      exact mul_le_mul_right (b true (Exterior.step (Exterior.start i) j (show i ≠ j from fun e => d (e ▸ a)) true) t ht) _
    simp [a]

end
end CoulombR12.ExteriorDetails
