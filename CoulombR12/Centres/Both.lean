import CoulombR12.Centres.Sum
import CoulombR12.Response.Theorem

/-! Realization of both kinds of charges on the actual secant kernel. -/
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

abbrev l (T : Twin P Q) := labels T.size T.l.one
abbrev rgt (T : Twin P Q) := labels T.size T.r.one

theorem measurable (T : Twin P Q) (e : Sym2 (Fin n)) : Measurable (T.kE e) :=
  (minimum_cost T.l.positive (by norm_num : (0:ℝ) ≤ 2) T.ha
    (regular (l T e) T.l.zero (min_le_left ..))
    (regular (rgt T e) T.r.zero (min_le_right ..))).1

theorem ordinary (T : Twin P Q) (e : Sym2 (Fin n)) (B : VlasovBackground) :
    ∃ p : Model (Pruning.cells B),
      p.extra (T.kE e) (duration P Q) = ENNReal.ofReal (Marks.moment 2 (l T e) (rgt T e)) ∧
      ∀ t, ENNReal.ofReal (p.factor ^ Pruning.cells B) * T.kE e t = T.kE e t := by
  obtain ⟨z,_,eq⟩ := (minimum_cost T.l.positive (by norm_num : (0:ℝ) ≤ 2) T.ha
    (regular (l T e) T.l.zero (min_le_left ..))
    (regular (rgt T e) T.r.zero (min_le_right ..))).2
  refine ⟨Model.single _ z,?_,by simp [Model.single]⟩
  rw [Model.extra_single,Marks.moment,T.l.size]
  exact eq

variable (x : Dates.Ready D A w.p Λ d M P) (y : Dates.Ready D A w.p Λ d M Q)
include x y

theorem pair (a : Marks.marked B A.ψ (l T e)) (b : Marks.marked B A.ψ (rgt T e))
    (floor : 1 ≤ N) (c : primary (l T e) ≤ N) (h : primary (rgt T e) ≤ N) :
    ∃ p : Model (Pruning.cells B),
      p.extra (T.kE e) (duration P Q) ≤ ENNReal.ofReal (totalC D) ∧
      p.keep (T.kE e) (Icc 0 (duration P Q)) ≤ ENNReal.ofReal (massC D * N^(Pruning.cells B+1)) := by
  unfold primary at c h
  rw [T.l.size] at c
  rw [T.r.size] at h
  exact marked (good (x.cert _ (x.marks _ a)) T.l.size) (good (y.cert _ (y.marks _ b)) T.r.size)
    (min_le_left ..) (min_le_right ..) floor T.ha c h

theorem diagonal (a : Response.eligible T B A w r e) :
    ∃ p : Model (Pruning.cells B),
      p.extra (T.kE e) (duration P Q) ≤ ENNReal.ofReal (totalC D) ∧
      p.keep (T.kE e) (Icc 0 (duration P Q)) ≤
        ENNReal.ofReal (massC D * (n:ℝ)^(3*Response.exponent B w r)) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
  have j := Scales.pos w (r+1)
  obtain ⟨p,f,m⟩ := pair (T:=T) (e:=e) x y a.1.1 a.2.1
    (Real.one_le_rpow h (show 0 ≤ 4*Scales.levels w (r+1) by positivity))
    (by rw [← T.l.size]; exact a.1.2) (by rw [← T.r.size]; exact a.2.2)
  refine ⟨p,f,m.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (mass_pos D).le))⟩
  rw [← Real.rpow_mul_natCast (zero_le_one.trans h)]
  apply Real.rpow_le_rpow_of_exponent_le h
  push_cast
  unfold Response.exponent
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Pruning.cells B)) j.le]

end
end CoulombR12.Centres
