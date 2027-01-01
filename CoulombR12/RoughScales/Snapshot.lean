import CoulombR12.Route.Terminal

/-! The δ³ terminal comparison in passage:eq:snapshot. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RoughScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Asymptotics
open Route (h₀ coarse)
variable {N : ℝ}

open Returns Route Route.Frame Probe
variable {V : Type u} [Fintype V] [DecidableEq V] {i v y : V}
    {a T D R s t C : ℝ} {p : V → RoughPin}
    {P : Density T} {G : Gate P} {c₀ : Sym2 V}
variable (d : Frame V a T)
attribute [local irreducible] Density.move Force.go

/-- The tight short-lag snapshot before enlarging the observation
radius for the rest of the proof. The parent and opposite vertex are
evaluated exactly at the pin time. -/
theorem snapshot (z : d.B = Window.canonical P) (l : d.edge v i) (u : Jump.Scale P C D N)
    (b : d.Trail G c₀ p i y C D R N s) (hi : d.free c₀ i) (hy : y ∈ d.inside c₀)
    (j : (p i).1 ∈ Icc 0 T) (ht : t ∈ Icc 0 s)
    (m : dist (d.position P p i t) (d.position P p y t) ≤ Jump.width C N)
    (w : |t-(p i).1| ≤ roughDelta N^3) :
    dist (d.position P p v (p i).1) (d.position P p y (p i).1) ≤
      (2*C+2*D)*roughDelta N^3 := by
  have r := u.rates
  have h := Icc_subset_Icc le_rfl b.interval.2 ht
  have a := d.path_speed z (b.speed _ hi.1)
  have c := d.path_speed z (b.speed _ hy)
  have k : dist (d.position P p v (p i).1) (d.position P p i (p i).1) ≤ Jump.width C N := by
    unfold position
    rw [d.walk z l p j j,Force.go_self _ _ j]
    unfold Probe.origin Fork.base
    rw [Prod.fst_add,add_zero,_root_.dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact (b.pin i hi).2.2.1
  have e := (_root_.dist_comm _ _).trans_le ((dist_eq_norm _ _).trans_le
    ((a t h _ j).trans (mul_le_mul_of_nonneg_left w r.dn)))
  have f := (dist_eq_norm _ _).trans_le ((c t h _ j).trans (mul_le_mul_of_nonneg_left w r.dn))
  have step {x y z : R3} {a b : ℝ} (j : dist x y ≤ a) (k : dist y z ≤ b) :
      dist x z ≤ a+b := (dist_triangle ..).trans (add_le_add j k)
  have hq : Jump.width C N ≤ C*roughDelta N^3 := by
    have q := Real.rpow_le_rpow_of_exponent_ge r.δpos r.unit (by norm_num : (3:ℝ) ≤ 150)
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at q
    exact mul_le_mul_of_nonneg_left q r.cn
  exact (step (step (step k e) m) f).trans (by linarith only [hq])

end
end CoulombR12.RoughScales
