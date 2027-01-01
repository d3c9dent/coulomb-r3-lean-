import CoulombR12.SingleAnchor.Remainder

/-! Obtain the same residual budget for a block measured through two approximate initial phases. -/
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

include g large in
lemma paired
    (f : c.R.Adj x y)
    (e : isolated B P Q x.val y.val (lesser w η n))
    (e' : isolated B P Q y.val x.val (lesser w η n))
    (ord : (Centres.l T s(x.val,y.val)).initialScale ≤ (rgt T s(x.val,y.val)).initialScale)
    (ix : err P Q x 0 ≤ 4*Restoration.R η n) (iy : err P Q y 0 ≤ 4*Restoration.R η n)
    (a : 0 ≤ Y) (s : Stays P Q y Y) :
    residual B P Q x.val (fee w cal c.slot M η D 0 Y n) := by
  intro t ht u hu
  have ne : x.val ≠ y.val := fun h => f.ne (Subtype.ext h)
  have np := T.l.positive
  have r := room large w η (band w c.slot) a np
  have nn : 0 ≤ lesser w η n := by unfold lesser restFee;positivity [(Rp η np)]
  have b := le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Rp η np).le)) r
  have start := initial ix iy
  obtain ⟨⟨tag,l⟩,tag',r'⟩ := g.pairs x y f
  rw [T.l.size] at l
  rw [T.r.size] at r'
  have l₀ := g.inp.first.data
  have r₀ := g.inp.second.data
  refine le_trans ?_ ((le_max_right ..).trans (le_max_right ..))
  exact residual_near (T:=T) g.cur g.fit ne (l₀.cert _ (l₀.marks _ tag))
    (r₀.cert _ (r₀.marks _ tag')) (by unfold Extraction.level; positivity) l r'
    (Real.rpow_pos_of_pos np _) nn a s e e' ⟨le_rfl,T.ha⟩ b
    (by linarith only [r,start]) ord t ht u hu

end
end CoulombR12.SingleAnchor
