import CoulombR12.SingleAnchor.Paid

/-! Absorb the response at a maximizing endpoint on the common prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingleAnchor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate R Rp width width_nn)
open Passages Passages.Angles
open Centres (rgt)
open Restore
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L M₁ : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
    {cal : Calibration B}

open Coordinates.Range (Scene Order Branch)
open Restoration (phase_nn fraction)
variable {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n} {V : Set H.verts}
    {x y z : H.verts} {c : Scene H} {ε K η β χ : ℝ}
    (g : Duo w cal A Λ M K d D Z η k b c T V)
    (large : 3 ≤ width D n)
    (h : x ∈ ({y,z} : Set H.verts))
    (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

include g in
lemma length_bound (x : H.verts) (ht : t₀ ∈ common P Q) :
    Real.exp (rate B*|t₀-0|) ≤ originCost w B Z k b := by
  have nn : 0 ≤ w.variation Z k b * B.T := by
    have u := g.tracks 0 (fun _ => x) (by
      intro i hi j hj _
      exact le_antisymm (le_trans (show i ≤ 0 from hi) (Nat.zero_le j))
        (le_trans (show j ≤ 0 from hj) (Nat.zero_le i))) (by simp)
    exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) u
  have h := apart (g.fit.trans B.hT_le_one) (show (0:ℝ) ∈ common P Q from ⟨le_rfl,T.ha⟩) ht
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) w.g])
    (rate_nn B))

include g large p tiny hm sm in
theorem bounded
    (zero : err P Q x 0 ≤ 4*Restoration.R η n)
    (a : 0 ≤ Y) (ht : t₀ ∈ common P Q) (top : err P Q x t₀ = Y)
    (bill : residual B P Q x.val (fee w cal c.slot M η D 0 Y n)) :
    Y ≤ finalCost w B Z k b 0 4 * boxScaleP0 n η := by
  have np := T.l.positive
  have xp := (boxScaleP0_pos (d:=η) np).le
  have o := fit_box g.hn1.le g.large le_rfl c.slot
  have l₀ : Restoration.R η n ≤ boxScaleP0 n η := by
    rw [add_zero] at o
    exact o.trans (mul_le_of_le_one_left xp (Real.rpow_le_one_of_one_le_of_nonpos g.hn1.le
      (neg_nonpos.mpr (last_pos w c.slot).le)))
  have fp := fee_nn w cal c.slot M η g.dp g.hn1 a le_rfl
  have u := (Restore.transfer T g.fit fp bill (show (0:ℝ) ∈ common P Q from ⟨le_rfl,T.ha⟩) ht).trans
    (mul_le_mul_of_nonneg_right (length_bound g x ht) (add_nonneg (phase_nn ..) fp))
  rw [top] at u
  obtain ⟨price,t⟩ := sm c.slot g.inp.first.index
  have m := (paid_bound p g.inp.first.index tiny g.large hm g.dp g.hn1 price a le_rfl).trans
    (fit_error g.hn1.le xp a (Restore.gap p g.inp.first.index tiny).1 o)
  have z := mul_le_mul_of_nonneg_left m (show 0 ≤ 2*(width D n+1) by linarith)
  unfold finalCost
  rw [mul_zero,zero_add]
  apply Restoration.absorb a xp t
  apply u.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith only [z,zero,l₀,fp,mul_nonneg (width_nn g.dp g.hn1) fp]

end
end CoulombR12.SingleAnchor
