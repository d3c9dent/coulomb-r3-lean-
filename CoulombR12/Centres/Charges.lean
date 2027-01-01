import CoulombR12.Centres.Transfer

/-! Full charges on a simple path, allowing one eligible internal edge. The two systems need only satisfy their own stopped tests. -/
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
open Reduction.Blocks Exterior Diagonal
variable {R : Rules (Fin n)} {J : Family (Fin n)} {i j₀ : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk i j₀}

lemma outer_mem {V : Type} [Fintype V] {q : Rules V} {J : Family V} {e : Sym2 V}
    (m : e ∈ J) (o : e ∉ edges q.H) : e ∈ Diagonal.outer q J :=
  Finset.mem_sdiff.mpr ⟨m,o⟩

theorem touch (tr : Along R J p) (m : e ∈ J) (o : e ∉ edges R.H) :
    touching29 R.H e := by
  apply Coordinates.touch (by simpa using tr.proper e m) (fun h => o ((Set.Finite.mem_toFinset _).mpr h))
  induction e using Sym2.ind with
  | _ v w =>
    rcases tr.crossing v w (outer_mem m o) with a|a
    · exact ⟨v,Sym2.mem_mk_left ..,tr.old v a.1⟩
    exact ⟨w,Sym2.mem_mk_right ..,tr.old w a.1⟩

variable (x : Side w D A Λ d M ε R.H T.size T.l.one)
    (y : Side w D A Λ d M ε R.H T.size T.r.one)
    (g : Allow D w A ε n) (k : Secant B w C)
include x y g k

theorem charges (r : ℕ) : Propagation.Charges R (duration P Q) (uniformC D)
    (2*(C*A.A*Real.log n)) (massC D*(n:ℝ)^(3*Response.exponent B w r)) T.kE
    (Response.eligible T B A w r) (joined T B A) := by
  intro J i j p tr q
  let I := Icc 0 (duration P Q)
  let amount := fun e => if e ∈ edges R.H then massC D*(n:ℝ)^(3*Response.exponent B w r)
    else 2*(C*A.A*Real.log n)*joined T B A e
  have exists_p (e : Sym2 (Fin n)) : ∃ a : Model (Pruning.cells B), e ∈ J →
      a.extra (T.kE e) (duration P Q) ≤ ENNReal.ofReal (uniformC D) ∧
      a.keep (T.kE e) I ≤ ENNReal.ofReal (amount e) := by
    by_cases m : e ∈ J
    · by_cases o : e ∈ edges R.H
      · obtain ⟨u,l,h⟩ := diagonal (T:=T) (e:=e) x.data y.data (q e m o)
        exact ⟨u,fun _ => ⟨l.trans (ENNReal.ofReal_le_ofReal (le_max_left ..)),
          by simpa only [amount,o,↓reduceIte] using h⟩⟩
      have b := touch tr m o
      obtain ⟨u,l,h⟩ := ordinary T e B
      refine ⟨u,fun _ => ⟨?_,?_⟩⟩
      · rw [l]
        refine ENNReal.ofReal_le_ofReal ((crossing (T:=T) x y g b).trans ?_)
        have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
        exact (Real.rpow_le_one_of_one_le_of_nonpos n₁ (neg_nonpos.mpr w.lower.le)).trans
          (uniformC_one D)
      · unfold Model.keep
        simp_rw [h]
        unfold amount
        rw [ite_eq_right o]
        exact combined (T:=T) (e:=e) x.data y.data x.look y.look k (x.off b) (y.off b)
    exact ⟨Model.single _ 0,fun h => (m h).elim⟩
  choose a pay using exists_p
  refine ⟨_,Model.cells a,fun e m => (pay e m).1,?_,?_⟩
  · intro e m o
    simpa only [Model.keep_eq,amount,o,↓reduceIte] using (pay e m).2
  intro e m o
  simpa only [Model.keep_eq,amount,o,↓reduceIte] using (pay e m).2

end
end CoulombR12.Centres
