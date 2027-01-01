import CoulombR12.Centres.Price

/-! Domination of the true block and preceding block by the R12 stamps of an ordinary edge. -/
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
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}

def adj (B : VlasovBackground) (A : Settings) (hn : 3 ≤ n)
    (f : Sym2 (Fin n) → LocalEdge P) (e : Sym2 (Fin n)) (j : Fin (blockCount n)) :=
  Graph.stamps B A hn f P.t₁ e j + prevWeight (Graph.stamps B A hn f P.t₁) e j

lemma stamp_nn (B : VlasovBackground) (A : Settings) (hn : 3 ≤ n)
    (f : Sym2 (Fin n) → LocalEdge P) (e : Sym2 (Fin n)) (j : Fin (blockCount n)) :
    0 ≤ Graph.stamps B A hn f P.t₁ e j := measureReal_nonneg

lemma stamp_le : Graph.stamps B A hn f P.t₁ e j ≤ adj B A hn f e j := by
  apply le_add_of_nonneg_right
  unfold prevWeight
  split
  · exact stamp_nn ..
  exact le_rfl

lemma adj_nn : 0 ≤ adj B A hn f e j := (stamp_nn ..).trans stamp_le

variable (x : Dates.Ready D A w.p Λ d M P)
include x

lemma block_eq (e : Sym2 (Fin n)) (j : Fin (blockCount n)) (hn : 3 ≤ n) :
    (Dates.physical B A (f e)).real (Graph.bin B.T (by exact_mod_cast hn : 3 ≤ (n:ℝ)) j) =
      blockList B.T A.A P (f e) j := by
  have z : ∀ N : ℝ, P.N = N → ∀ (h : 3 ≤ N) (i : Fin (blockCount N)),
      (Dates.physical B A (f e)).real (Graph.bin B.T h i) =
        P.blockWeight (f e).left (f e).right B.T A.A (i.val+1) := by
    rintro _ rfl h i
    exact Pins.actual_bin (f e) x.setup.h0 B.hT x.stop A.tp A.ap h i
  exact z _ x.size _ _

lemma block_le (off : ¬ Marks.marked B A.ψ (f e)) (hn : 3 ≤ n) (j : Fin (blockCount n)) :
    blockList B.T A.A P (f e) j ≤ Graph.stamps B A hn f P.t₁ e j := by
  rw [← block_eq (f:=f) x e j hn,Graph.stamps,x.restricted off]
  exact le_mul_of_one_le_left measureReal_nonneg
    (x.setup.ratio_lb B A _ ⟨x.date.le,le_rfl⟩)

lemma adjacent (off : ¬ Marks.marked B A.ψ (f e)) (hn : 3 ≤ n) (j : Fin (blockCount n)) :
    0 ≤ P.blockWeight (f e).left (f e).right B.T A.A j.val + blockList B.T A.A P (f e) j ∧
    P.blockWeight (f e).left (f e).right B.T A.A j.val + blockList B.T A.A P (f e) j ≤
      adj B A hn f e j := by
  let w₀ := fun i => blockList B.T A.A P (f e) i
  have l (i) : 0 ≤ w₀ i := by
    unfold w₀
    rw [← block_eq (f:=f) x e i hn]
    exact measureReal_nonneg
  rw [add_comm]
  have q := block_le (f:=f) x off hn
  unfold adj prevWeight
  split
  next g =>
    let i : Fin (blockCount n) := ⟨j.val-1,by omega⟩
    have v : P.blockWeight (f e).left (f e).right B.T A.A j.val = w₀ i := by
      simp [w₀,i,blockList,Nat.sub_add_cancel (show 1 ≤ j.val by omega)]
    rw [v]
    exact ⟨add_nonneg (l j) (l i),add_le_add (q j) (q i)⟩
  next g =>
    have v : P.blockWeight (f e).left (f e).right B.T A.A j.val = 0 := by
      simp [show j.val = 0 by omega,GroupSystem.blockWeight]
    rw [v,add_zero,add_zero]
    exact ⟨l j,q j⟩

end
end CoulombR12.Centres
