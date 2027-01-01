import CoulombR12.Lag.Integrated
import CoulombR12.Centres.Diagonal

/-! The physical multiplier of R12 equation encounter:clip, extended by a lower bound of one off the active set. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Lag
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
open Reduction.Blocks Exterior
open Passages.Individual
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n} {L ζ : ℝ}

def high (P : GroupSystem n) (A : Settings) (u : LocalEdge P) :=
  P.N^(-A.ψ/100) ≤ primary u

def limit (B : VlasovBackground) (A : Settings) (u : LocalEdge P) :=
  Graph.total B A u P.t₁ / P.N^A.ζ

def radial (u : LocalEdge P) (t : ℝ) := 1 + |t-centre u| / Angles.duration u

def clip (B : VlasovBackground) (A : Settings) (u : LocalEdge P) (t : ℝ) :=
  max 1 (if high P A u then min (radial u t) (limit B A u) else limit B A u)

def multiplier (B : VlasovBackground) (A : Settings) (f : Sym2 (Fin n) → LocalEdge P) :
    Repetition.Multiplier (Fin n) where
  val e := clip B A (f e)
  one _ _ := le_max_left ..
  measurable e := by
    by_cases h : high P A (f e)
    · unfold clip
      simp only [h,↓reduceIte]
      unfold radial
      fun_prop
    unfold clip
    simp only [h,↓reduceIte]
    exact measurable_const

lemma clip_one (B : VlasovBackground) (A : Settings) (u : LocalEdge P) (t) :
    1 ≤ clip B A u t := le_max_left ..

lemma limit_one (p : P.N^A.ζ < Graph.total B A u P.t₁) : 1 ≤ limit B A u :=
  (one_le_div (Real.rpow_pos_of_pos P.hN _)).mpr p.le

lemma clip_le (p : P.N^A.ζ < Graph.total B A u P.t₁) (t) : clip B A u t ≤ limit B A u := by
  apply max_le (limit_one p)
  split
  · exact min_le_right ..
  exact le_rfl

lemma radial_one (x : Graph.Setup P) (u : LocalEdge P) (t : ℝ) :
    1 ≤ radial u t := by
  have h := (Marks.trace x.h0 u).pos _ (Marks.trace x.h0 u).first_mem
  have v : 0 < Angles.duration u := div_pos h (x.pos u)
  exact le_add_of_nonneg_right (by positivity)

lemma clip_radial (x : Graph.Setup P) (m : high P A u) (t : ℝ) :
    clip B A u t ≤ radial u t := by
  unfold clip
  rw [ite_eq_left m]
  exact max_le (radial_one x u t) (min_le_left ..)

lemma costly (g : clip B A u C < limit B A u) :
    high P A u ∧ radial u C ≤ clip B A u C := by
  unfold clip at g ⊢
  split at g
  next k =>
    rw [ite_eq_left k]
    exact ⟨k,(min_eq_left (lt_of_not_ge fun l => g.not_ge ((min_eq_right l).symm.le.trans
      (le_max_right ..))).le).symm.le.trans (le_max_right ..)⟩
  exact (g.not_ge (le_max_right ..)).elim

end
end CoulombR12.Lag
