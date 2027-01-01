import CoulombR3.Section3.DiagonalTransfer
import CoulombR12.ExteriorBounds.Mask

/-! The stopped expansion and absorption from ATG ExternalBackward with a bounded masked kernel. The final matrix comparison uses the true kernel. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Sync Reduction.Blocks Exterior
variable {V : Type} [Fintype V] {H D : Support V} {r : Rules V} {k : Kernel V}
    {X : Signal V} {s N α σ ε δ : ℝ}

theorem expansion (hs : 0 ≤ s) (su : s ≤ 1) (lim : Diagonal.Limited k s)
    (eq : equation r k s X) (finite : ∀ i, X i s ≠ ⊤)
    (inside : ∀ i ∈ r.H.verts, ∀ t ∈ Icc (0:ℝ) s, X i t ≤ 1) :
    ∃ Y : ℝ, 1 ≤ Y ∧ (∀ i t, t ∈ Icc (0:ℝ) s → X i t ≤ ENNReal.ofReal Y) ∧
      (∀ U : ℝ, 1 ≤ U → (∀ i t, t ∈ Icc (0:ℝ) s →
        (⨆ d, stopped r false k Y d (start i) t) ≤ ENNReal.ofReal U) → Y ≤ U) ∧
      returned r k X s ≤ returnCost r k Y s := by
  obtain ⟨L,hl,kx⟩ := lim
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
  refine ⟨Y,yp,xy,?_,?_⟩
  · intro U up cost
    have a : T ≤ ENNReal.ofReal U := max_le (by simpa using ENNReal.ofReal_le_ofReal up)
      (iSup_le fun i => iSup_le fun t => iSup_le fun h =>
        (b false (start i) t h).trans (cost i t h))
    simpa [Y,ENNReal.toReal_ofReal (show 0 ≤ U by linarith)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top a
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
      exact mul_le_mul_right (b true (step (start i) j (show i ≠ j from fun e => d (e ▸ a)) true) t ht) _
    simp [a]

def Costs (r : Rules V) (k : Kernel V) (s N δ ε α σ : ℝ) :=
  ∀ Y : ℝ, 1 ≤ Y →
    (∀ i t, t ∈ Icc (0:ℝ) s → ∀ d, stopped r false k Y d (start i) t ≤
      ENNReal.ofReal (N^(1+δ+3*ε) + N^(-15:ℝ)*Y)) ∧
    returnCost r k Y s ≤ ENNReal.ofReal (N^(4*ε-min α σ) + N^(-15:ℝ)*Y)

def Absorb (δ ε α σ N : ℝ) :=
  ∀ Y Q : ℝ, 0 ≤ Y →
    Y ≤ 1 + N ^ (1 + δ + 3 * ε) + N ^ (-15 : ℝ) * Y →
    Q ≤ N ^ (4 * ε - min α σ) + N ^ (-15 : ℝ) * Y →
    Y ≤ N ^ (2:ℝ) ∧ Q ≤ N ^ (-min α σ / 2)

theorem solve (hs : 0 ≤ s) (su : s ≤ 1) (lim : Diagonal.Limited k s)
    (mk : ∀ e, Measurable (k e)) (np : 0 < N)
    (abs : Absorb δ ε α σ N) (costs : Costs r (restrict r.H k) s N δ ε α σ) :
    Outside r k s N α σ := by
  obtain ⟨L,hl,kx⟩ := lim
  apply solve_outside su hs hl kx mk
  intro X eq finite inside
  have m : Diagonal.Limited (restrict r.H k) s :=
    ⟨L,hl,fun i t h => (smaller r.H k i t).trans (kx i t h)⟩
  obtain ⟨Y,yp,xy,least,ret⟩ := expansion hs su m (use_eq eq) finite inside
  rw [use_return]
  obtain ⟨a,b⟩ := costs Y yp
  have y0 : 0 ≤ Y := by linarith
  have bound : Y ≤ 1 + N^(1+δ+3*ε) + N^(-15:ℝ)*Y := by
    apply least
    · have q : 0 ≤ N^(1+δ+3*ε) := by positivity
      have z : 0 ≤ N^(-15:ℝ)*Y := by positivity
      linarith
    intro i t ht
    apply iSup_le
    intro d
    exact (a i t ht d).trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨u,v⟩ := abs Y (N^(4*ε-min α σ) + N^(-15:ℝ)*Y) y0 bound le_rfl
  rw [Real.rpow_two] at u
  exact ⟨fun i t h => (xy i t h).trans (ENNReal.ofReal_le_ofReal u),
    ret.trans (b.trans (ENNReal.ofReal_le_ofReal v))⟩

end
end CoulombR12.ExteriorBounds
