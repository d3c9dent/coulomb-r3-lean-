import CoulombR12.Centres.Budget
import CoulombR12.Pruning.Table

/-! The marked-edge data needed by the repeat calculation. All constants are independent of the graph strength. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Repetition
variable {V E : Type} {J : ℕ} {s N C L : ℝ}
open Passages Angles
variable {B : VlasovBackground} {D : Calibration B} {u v Q R M : ℝ} {f g : ℝ → ℝ}
    {n : ℕ} {P : GroupSystem n} {e : LocalEdge P}

def kick (D : Calibration B) := D.K2 * D.theta
def unit (D : Calibration B) := 2 * (2/(D.c/2)) * kick D
def massC (D : Calibration B) := 8 * D.K3
def totalC (D : Calibration B) := (Pruning.cells B:ℝ) * unit D + massC D
lemma kick_pos (D : Calibration B) : 0 < kick D := mul_pos D.pos2 D.tp
lemma unit_pos (D : Calibration B) : 0 < unit D := by unfold unit; positivity [D.cp,kick_pos D]
lemma mass_pos (D : Calibration B) : 0 < massC D := mul_pos (by norm_num) D.pos3
lemma total_pos (D : Calibration B) : 0 < totalC D := by
  unfold totalC
  positivity [unit_pos D,mass_pos D]

instance (B : VlasovBackground) : NeZero (Pruning.cells B) :=
  ⟨by unfold Pruning.cells count; omega⟩

structure Good (D : Calibration B) (N u Q : ℝ) (f : ℝ → ℝ) : Prop where
  law : LocalLaw N Q f u B.T (cell B.T B.L0) D.c
  bound : impulse N u f ≤ kick D * Q

theorem good (a : D.Applies e) (h : P.N = N) :
    Good D N P.t₁ e.initialScale (P.r e.left e.right) := by
  subst N
  obtain ⟨F,q,c,_,_,t,l,x,_⟩ := a
  rw [← q]
  refine ⟨?_,?_⟩
  · simpa only [q,c,t,l] using F.law
  · have y : F.K₂ = D.K2 := by rw [Profile.K₂,Calibration.K2,c,t,l]
    have z : impulse P.N P.t₁ (P.r e.left e.right) ≤ F.K₂ * pulseTheta P.N F.p F.Q * F.Q :=
      F.law.total.2
    rw [y] at z
    exact z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x D.pos2.le) F.hQ.le)

namespace Good
variable (a : Good D N u Q f)
include a

theorem reg : Repeat.Regular u f := ⟨a.law.cont,a.law.pos⟩
theorem sub (su : s ≤ u) : Repeat.Regular s f :=
  ⟨a.law.cont.mono (Icc_subset_Icc_right su),fun _ h => a.law.pos _ (Icc_subset_Icc_right su h)⟩

theorem mass (su : s ≤ u) (hm : 0 ≤ M) (cap : peak N Q f u ≤ M) :
    Repeat.mass N f (Icc 0 s) ≤ D.K3 * M :=
  (a.law.cellmass hm measurableSet_Icc (Icc_subset_Icc_right su)
    (fun _ h => (a.law.maximum (Icc_subset_Icc_right su h)).trans cap)).1

theorem choose (su : s ≤ u) (i : ℕ) :
    ∃ z : ℝ, ∀ t ∈ Icc 0 s ∩ block (cell B.T B.L0) i, D.c/2 * Q * |t-z| ≤ f t := by
  have h : Icc 0 s ⊆ Icc 0 u := Icc_subset_Icc_right su
  obtain ⟨z,_,m⟩ := on_cell a.law.toTrace a.law.low a.law.cu a.law.cp h
    (p:=0) (fun _ b => (a.law.pos _ (h b)).le) i
  exact ⟨z,fun t b => by simpa only [zero_add,mul_assoc] using m t b⟩
end Good

end
end CoulombR12.Centres
