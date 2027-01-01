import CoulombR12.SingleAnchor.Bound

/-! A pair of approximate initial phases controls the two paths simultaneously. -/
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

include g large p tiny hm sm in
theorem ordered (f : c.R.Adj x y)
    (e : isolated B P Q x.val y.val (lesser w η n))
    (e' : isolated B P Q y.val x.val (lesser w η n))
    (ord : (Centres.l T s(x.val,y.val)).initialScale ≤ (rgt T s(x.val,y.val)).initialScale)
    (ix : err P Q x 0 ≤ 4*Restoration.R η n) (iy : err P Q y 0 ≤ 4*Restoration.R η n) :
    keeps P Q ({x,y} : Set H.verts) (finalCost w B Z k b 0 4 * boxScaleP0 n η) := by
  have m : x ∈ ({x,y} : Set H.verts) := by simp
  have r : y ∈ ({x,y} : Set H.verts) := by simp
  obtain ⟨Y,a,h,z,u,t,ht,top⟩ := maximum T m
  suffices q : Y ≤ finalCost w B Z k b 0 4 * boxScaleP0 n η from
    fun i hi t ht => (h i hi t ht).trans q
  simp only [mem_insert_iff,mem_singleton_iff] at u
  rcases u with rfl|rfl
  · exact bounded g large p tiny hm sm ix a ht top
      (paired g large f e e' ord ix iy a (h y r))
  exact bounded g large p tiny hm sm iy a ht top
    (paired g large f.symm e' e (by rw [Sym2.eq_swap];exact ord) iy ix a (h x m))

end
end CoulombR12.SingleAnchor
