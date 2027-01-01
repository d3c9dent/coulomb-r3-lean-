import CoulombR12.WordBounds.Edges

/-! Only edges wholly outside can belong to either heavy ring. Their initial scales coincide across histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

structure Witness (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (Λ : Finset ℝ) (d M : ℝ) (f : Sym2 (Fin n) → LocalEdge P) (k : ℕ) : Prop where
  history : History D w A Λ d M P
  source : ∀ {G : SimpleGraph (Fin n)}, graphNullity G ≤ w.R →
    Lag.Estimate G (sums B A f P.t₁) w.R k ((n:ℝ)^A.ζ) (Lag.multiplier B A f)
  active : ∀ {I : Full n} {e}, e ∈ ringSet B A f I → Active B A (f e)

structure Two (T : Twin P Q) (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (H : Full n) (Λ : Finset ℝ) (d M ε C : ℝ) (k : ℕ) : Prop where
  pair : Comparison T D w A H Λ d M ε C
  lft : Witness D w A Λ d M (l T) k
  rht : Witness D w A Λ d M (rgt T) k
  margin : 2*ε ≤ A.ζ

namespace Two
variable (x : Two T D w A H Λ d M ε C k)
include x

theorem agreement (ext : ∀ e ∈ I.edgeSet, outer H e)
    (h : e ∈ ringSet B A (l T) I ∪ ringSet B A (rgt T) I) :
    ¬Marks.marked B A.ψ (l T e) ∧ ¬Marks.marked B A.ψ (rgt T e) ∧
      (l T e).initialScale = (rgt T e).initialScale := by
  have j := Finset.mem_union.mp h
  have m := j.elim inside inside
  have ne : ¬e.IsDiag := by simpa using I.edgeSet_subset m
  have off := x.pair.agree ne (ext e m)
  have a : ¬Marks.marked B A.ψ (l T e) :=
    j.elim (fun p => (x.lft.active p).off) (fun p => mt off.mp (x.rht.active p).off)
  refine ⟨a,mt off.mpr a,?_⟩
  have i (v) (k : v ∈ e) : v ∉ H.verts := by
    intro g
    have t : Crossing H e := ⟨ext e m,v,k,g⟩
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
    have small := Real.rpow_le_rpow_of_exponent_le one x.margin
    exact j.elim (fun p => (Lag.cyclic_info p).2.not_ge ((x.pair.left.edge e t).trans small))
      (fun p => (Lag.cyclic_info p).2.not_ge ((x.pair.right.edge e t).trans small))
  obtain ⟨b,c⟩ := codes ne (fun v k => x.pair.outside v (i v k)) T
  exact Marks.coincide (T.l.size.trans T.r.size.symm) b c

theorem cost (ext : ∀ e ∈ I.edgeSet, outer H e)
    (h : e ∈ ringSet B A (l T) I ∪ ringSet B A (rgt T) I) :
    CycleMix.pay n (Repeat.radius (l T e)) (Repeat.radius (rgt T e))
      (Icc 0 (duration P Q)) (fun t => Real.sqrt
        (factorAt B A (l T) I e t * factorAt B A (rgt T) I e t)) ≤
      ENNReal.ofReal (mixed n * Real.sqrt (sums B A (l T) P.t₁ e * sums B A (rgt T) Q.t₁ e)) := by
  obtain ⟨a,b,eq⟩ := x.agreement ext h
  unfold factorAt scale mixed
  by_cases m : e ∈ ringSet B A (l T) I
  · have ap := x.lft.active m
    rw [←T.l.size]
    by_cases k : e ∈ ringSet B A (rgt T) I
    · simp only [m,k,↓reduceIte]
      exact CycleMix.History.joint x.lft.history x.rht.history eq ap (x.rht.active k)
    simp only [m,k,↓reduceIte,mul_one]
    exact CycleMix.History.just x.lft.history x.rht.history eq ap b
  have k := (Finset.mem_union.mp h).resolve_left m
  simp only [m,k,↓reduceIte,one_mul]
  rw [←T.r.size,CycleMix.pay_swap,mul_comm (sums B A (l T) P.t₁ e),Coordinates.duration,min_comm]
  exact CycleMix.History.just x.rht.history x.lft.history eq.symm (x.rht.active k) a

theorem widthMix (ext : ∀ e ∈ I.edgeSet, outer H e)
    (p : Sym2 (Fin n) → Model (Pruning.cells B))
    (paid : ∀ e ∈ I.edgeSet, Pair.Paid T D w A C e (p e))
    (h : e ∈ ringSet B A (l T) I ∪ ringSet B A (rgt T) I) :
    (∫⁻ t in Icc 0 (duration P Q), adjusted (Model.cells p) T.kE e t *
       ENNReal.ofReal (Real.sqrt (factorAt B A (l T) I e t * factorAt B A (rgt T) I e t))) ≤
      ENNReal.ofReal (mixed n * Real.sqrt (sums B A (l T) P.t₁ e * sums B A (rgt T) Q.t₁ e)) := by
  have m := (Finset.mem_union.mp h).elim inside inside
  have eq := (paid e m).equal (x.agreement ext h).1
  refine le_trans (le_of_eq ?_) (x.cost ext h)
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have r : adjusted (Model.cells p) T.kE e t = T.kE e t := by
    rw [adjusted]
    exact eq t
  dsimp only
  rw [r]
  change wordKernel 2 n (duration P Q) (Repeat.radius (l T e)) (Repeat.radius (rgt T e)) t * _ = _
  rw [wordKernel,indicator_of_mem ht]
  rfl

end Two

end
end CoulombR12.WordBounds
