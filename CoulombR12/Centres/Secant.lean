import CoulombR12.Centres.Views

/-! The physical inequality on every true block of the common prefix and on its union. -/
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
variable (x : Dates.Ready D A w.p Λ d M P) (y : Dates.Ready D A w.p Λ d M Q)
    (h : Views B w A P) (g : Views B w A Q) (k : Secant B w C)

def bill (T : Twin P Q) (B : VlasovBackground) (A : Settings) (C : ℝ) (e : Sym2 (Fin n))
    (j : Fin (blockCount n)) :=
  C*A.A*Real.log n * Real.sqrt (adj B A T.size (l T) e j * adj B A T.size (rgt T) e j)

abbrev portion (T : Twin P Q) (B : VlasovBackground) (j : Fin (blockCount n)) :=
  Icc 0 (duration P Q) ∩ Graph.bin B.T (by exact_mod_cast T.size : 3 ≤ (n:ℝ)) j

def joined (T : Twin P Q) (B : VlasovBackground) (A : Settings) :=
  Diagonal.joinedWeight (sums B A (l T) P.t₁) (sums B A (rgt T) Q.t₁)

include x y h g k

theorem piece (a : ¬ Marks.marked B A.ψ (l T e)) (b : ¬ Marks.marked B A.ψ (rgt T e))
    (j : Fin (blockCount n)) :
    (∫⁻ t in portion T B j, T.kE e t) ≤ ENNReal.ofReal (bill T B A C e j) := by
  have m : 3 ≤ (n:ℝ) := by exact_mod_cast T.size
  have r := (min_le_left P.t₁ Q.t₁).trans x.stop
  have s := k.bound m A.ap r _ _ (h (l T e) _ ⟨T.ha,min_le_left ..⟩)
    (g (rgt T e) _ ⟨T.ha,min_le_right ..⟩) j
  obtain ⟨u,v⟩ := adjacent (f:=l T) x a T.size j
  obtain ⟨i,o⟩ := adjacent (f:=rgt T) y b T.size j
  have p : 0 ≤ C*A.A*Real.log n := by positivity [k.one,A.ap,log_pos_of_three_le m]
  exact s.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul v o i adj_nn)) p))

theorem combined (a : ¬ Marks.marked B A.ψ (l T e)) (b : ¬ Marks.marked B A.ψ (rgt T e)) :
    (∫⁻ t in Icc 0 (duration P Q), T.kE e t) ≤
      ENNReal.ofReal (2*(C*A.A*Real.log n)*joined T B A e) := by
  have m : 3 ≤ (n:ℝ) := by exact_mod_cast T.size
  have p : 0 ≤ C*A.A*Real.log n := by positivity [k.one,A.ap,log_pos_of_three_le m]
  have q := Diagonal.bin_mass _ _ (stamp_nn B A T.size (l T)) (stamp_nn B A T.size (rgt T))
    e (T.kE e) (wordBin B.T m) p (piece (T:=T) (e:=e) x y h g k a b)
  unfold Graph.stamps at q
  rw [x.setup.sum_stamps _ _ _ ⟨x.date.le,le_rfl⟩,y.setup.sum_stamps _ _ _ ⟨y.date.le,le_rfl⟩] at q
  exact q

end
end CoulombR12.Centres
