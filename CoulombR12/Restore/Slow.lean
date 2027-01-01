import CoulombR12.Restore.Cells
import CoulombR12.Restore.Field

/-! Two-way propagation of a primitive disturbance within a slow pair. Each cell uses its own first-moment centre. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate)
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
open Passages Angles
open Centres (rgt)
variable {cal : Calibration B}

def gain (B : VlasovBackground) (L C : ℝ) :=
  2+2*multiplier (2*C+B.L0)*(1+2*L+B.L0)

lemma one_gain (B : VlasovBackground) (l : 0 ≤ L) (c : 0 ≤ C) : 1 ≤ gain B L C := by
  unfold gain multiplier
  exact (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_right (by positivity [B.hL0]))

lemma response_cell (cur : Curvature B) (fit : duration P Q ≤ B.T)
    (c : 0 ≤ C) (ne : i₀ ≠ j₀) (h : CellControl B T s(i₀,j₀) L C)
    (rad : ∀ r ∈ common P Q, ‖edgeX P i₀ j₀ r‖ ≤ R)
    (hs : s ∈ slice B P Q k) (ht : t₀ ∈ slice B P Q k) (y : 0 ≤ Y) (m : 0 ≤ M)
    (phase : Stays P Q j₀ Y)
    (drive : ∀ u ∈ common P Q, ‖excess B P Q i₀ j₀ s u‖ ≤ M) :
    distE P Q i₀ j₀ t₀ + (M+B.L0*R*Y) ≤ gain B L C *
      (distE P Q i₀ j₀ s + (M+B.L0*R*Y)) := by
  have al := fit.trans B.hT_le_one
  have sub := uIcc_subset_Icc hs.1 ht.1
  have hl := B.hL0
  obtain ⟨mass,z,mom⟩ := in_slice h fit hs ht
  let D := B.L0*R*Y
  have dp : 0 ≤ D := mul_nonneg (mul_nonneg hl ((norm_nonneg _).trans (rad s hs.1))) y
  have rest (u) (hu : u ∈ uIcc s t₀) :
      ‖dw P Q i₀ j₀ u - dw P Q i₀ j₀ s - ∫ r in s..u, load B P Q i₀ j₀ r‖ ≤ M+D := by
    rw [identity T fit i₀ j₀ hs.1 (sub hu)]
    apply (norm_add_le ..).trans
    refine add_le_add (drive u (sub hu)) (le_trans ?_ (mul_le_of_le_one_right dp
      (apart al hs.1 (sub hu))))
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    have a := sub (uIcc_subset_uIcc left_mem_uIcc hu (uIoc_subset_uIcc hr))
    exact shift_price cur fit rad a (phase.x a)
  have fin := arc_response (apart al hs.1 ht.1) (C:=2*C+B.L0) (by positivity)
    (add_nonneg m dp)
    (w₀:=dw P Q i₀ j₀) (x:=dy P Q i₀ j₀) (f:=load B P Q i₀ j₀)
    (b₁:=fun u => 2*T.K s(i₀,j₀) u+B.L0)
    ((((vc T i₀).sub (vc T j₀)).mono sub).intervalIntegrable)
    (((load_cont T fit i₀ j₀).mono sub).intervalIntegrable)
    ((((continuousOn_const.mul (K_cont T _)).add continuousOn_const).mono sub).intervalIntegrable)
    (fun _ hu => add_nonneg (mul_nonneg (by norm_num) (K_nonneg T _ (sub hu))) hl)
    (fun _ hu _ hv => move_pair T _ _ (sub hu) (sub hv))
    (fun _ hu => price T B ne (sub hu)) rest mass mom
  change _ + (M+D) ≤ _
  unfold gain distE
  unfold D at *
  linarith only [fin,norm_nonneg (dy P Q i₀ j₀ s),norm_nonneg (dw P Q i₀ j₀ s)]

def slowNorm (B : VlasovBackground) (L C R M Y : ℝ) :=
  gain B L C ^ Pruning.cells B * (2*M+B.L0*R*Y)
def slowFee (B : VlasovBackground) (L C R M Y : ℝ) :=
  M + (2+B.L0)*slowNorm B L C R M Y + B.L0*R*Y

theorem slow (cur : Curvature B) (fit : duration P Q ≤ B.T)
    (l : 0 ≤ L) (c : 0 ≤ C) (ne : i₀ ≠ j₀) (low : CellControl B T s(i₀,j₀) L C)
    (rad : ∀ r ∈ common P Q, ‖edgeX P i₀ j₀ r‖ ≤ R)
    (a : 0 ≤ Y) (m : 0 ≤ M) (z : Stays P Q j₀ Y)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (zero : dy P Q i₀ j₀ s = 0) (start : dw P Q i₀ j₀ s = 0)
    (ht : t₀ ∈ common P Q) : distE P Q i₀ j₀ t₀ ≤ slowNorm B L C R M Y := by
  let f := fun t => distE P Q i₀ j₀ t + (2*M+B.L0*R*Y)
  have rp := (norm_nonneg _).trans (rad s hs)
  have nn : 0 ≤ 2*M+B.L0*R*Y := by positivity [B.hL0]
  have fn (t) (_ : t ∈ common P Q) : 0 ≤ f t := by unfold f distE; positivity
  have r := all_cells (cell_spec B.hT B.hL0).1 fit (one_gain B l c) fn
    (fun _ _ hx _ hy => response_cell cur fit c ne low rad hx hy a (by positivity) z
      (fun _ hu => difference h h' hx.1 hu)) hs ht
  have o : f s = 2*M+B.L0*R*Y := by simp [f,distE,zero,start]
  rw [o] at r
  exact (le_add_of_nonneg_right nn).trans r

end
end CoulombR12.Restore
