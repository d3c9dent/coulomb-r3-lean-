import CoulombR12.Restore.Joint

/-! Propagation of a nonzero relative error through all encounter cells. The absolute initialization time need not be a pin. -/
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

theorem nearby (cur : Curvature B) (fit : duration P Q ≤ B.T)
    (l : 0 ≤ L) (c : 0 ≤ C) (ne : i₀ ≠ j₀) (low : CellControl B T s(i₀,j₀) L C)
    (rad : ∀ r ∈ common P Q, ‖edgeX P i₀ j₀ r‖ ≤ R)
    (a : 0 ≤ Y) (m : 0 ≤ M) (z : Stays P Q j₀ Y)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (start : distE P Q i₀ j₀ s + 2*M ≤ 2*M₁)
    (ht : t₀ ∈ common P Q) : distE P Q i₀ j₀ t₀ ≤ slowNorm B L C R M₁ Y := by
  let f := fun t => distE P Q i₀ j₀ t + (2*M+B.L0*R*Y)
  have rp := (norm_nonneg _).trans (rad s hs)
  have nn : 0 ≤ 2*M+B.L0*R*Y := by positivity [B.hL0]
  have fn (t) (_ : t ∈ common P Q) : 0 ≤ f t := by unfold f distE; positivity
  have r := all_cells (cell_spec B.hT B.hL0).1 fit (one_gain B l c) fn
    (fun _ _ hx _ hy => response_cell cur fit c ne low rad hx hy a (by positivity) z
      (fun _ hu => difference h h' hx.1 hu)) hs ht
  have o : f s ≤ 2*M₁+B.L0*R*Y := by unfold f; linarith only [start]
  exact (le_add_of_nonneg_right nn).trans (r.trans (mul_le_mul_of_nonneg_left o
    (pow_nonneg (zero_le_one.trans (one_gain B l c)) _)))

end
end CoulombR12.SingleAnchor
