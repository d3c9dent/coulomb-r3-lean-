import CoulombR12.ShortPaths.Grid
import CoulombR12.ShortPaths.Split

/-! Apply the short-interval estimates to the actual word, with an endpoint kernel restriction only in length two. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open PathProduct ScalePaths

def moment (B : IntervalBackground) (s b R : ℝ) (X Y : ℝ → PhasePoint) (Q : ι → ℝ)
    (a : Fin (k+1) → ι) :=
  score B (Icc 0 s) (FanDetails.C₃ B R) (pos X) (vel X) (pos Y) (vel Y)
    (fun j => b / Q (a j)) (fun j => Q (a j)) (fun _ => false)

structure Pair (B : IntervalBackground) (s b R N K : ℝ) (X Y : ℝ → PhasePoint) (k : ℕ) : Prop where
  time : s ∈ Icc 0 B.T
  local_time : B.Short (Icc 0 s)
  left : Track s b R X
  right : Track s b R Y
  left_pos : ∀ t ∈ Icc 0 s, ‖pos X t‖ ≤ R
  right_pos : ∀ t ∈ Icc 0 s, ‖pos Y t‖ ≤ R
  pair : k = 1 → Bounded (Icc 0 s) b N K (pos X) (pos Y)

theorem moments (B : IntervalBackground) (R K : ℝ) (rn : 0 ≤ R) (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ N b : ℝ, 1 ≤ N → 0 < b → b ≤ 1 →
    ∀ (ι : Type) [Fintype ι] (Q : ι → ℝ), Grid b Q →
    ∀ s X Y, Pair B s b R N K X Y k → ∀ a : Fin (k+1) → ι,
      moment B s b R X Y Q a ≤ ENNReal.ofReal (D*N^(1/3:ℝ)/b) := by
  obtain ⟨D,dp,d⟩ := ScalePaths.price B (FanDetails.C₃ B R) R R K rn rn k hk
  refine ⟨D,dp,?_⟩
  intro N b hn hb hb1 ι i Q g s X Y h a
  have qp (j : Fin (k+1)) := (Real.sqrt_pos.mpr hb).trans_le (g.valid (a j)).1
  refine d _ measurableSet_Icc (Icc_subset_Icc (by linarith [B.hTbar]) h.time.2)
    h.local_time b N hb hb1 hn (pos X) (vel X) (pos Y) (vel Y)
    h.left.meas.fst h.left.meas.snd h.right.meas.fst h.right.meas.snd
    h.left_pos h.right_pos ?_ _ _ (fun j => div_pos hb (qp j)) qp
    (fun j => (g.valid (a j)).2) ?_ _
  · refine fun e => ⟨?_,h.pair e⟩
    intro t ht v hv
    rw [abs_sub_comm,←dist_eq_norm]
    exact h.right.lip ht hv
  · intro j
    exact (div_mul_cancel₀ _ (qp j).ne').symm.le

theorem sum [Fintype ι] (hR : B.C0+B.Emax ≤ R) (hb : 0 < b) (hb1 : b ≤ 1)
    (g : Grid b Q) (hk : 1 ≤ k) (h : Pair B s b R N K X Y k)
    (fin : ∀ a : Fin (k+1) → ι, moment B s b R X Y Q a ≠ ⊤) :
    (law B k).real (allHits B s b X Y k) ≤
    shortCost B R k * b^(2*k)*Real.sqrt b +
      ∑ a : Fin (k+1) → ι, b^(2*(k+1)) * (moment B s b R X Y Q a).toReal := by
  refine (split h.time hb hR h.left h.right Q).trans ?_
  exact by_class (B:=B) (J:=Icc 0 s) (C:=FanDetails.C₃ B R)
    (X:=pos X) (V:=vel X) (Z:=pos Y) (U:=vel Y)
    hb h.left.meas.fst h.left.meas.snd h.right.meas.fst h.right.meas.snd
    (fun (a : Fin (k+1) → ι) j => b/Q (a j)) (fun a j => Q (a j)) (fun _ _ => false)
    (someLight B s b R X Y Q k) _ (first_case h.time hb hb1 hR h.left h.right g hk) fin

end
end CoulombR12.ShortPaths
