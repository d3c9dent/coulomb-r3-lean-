import CoulombR12.Restore.Anchor
import CoulombR12.Restore.Impulse
import CoulombR12.Restore.Angular
import CoulombR12.Restore.Travel

/-! Residual for a jointly marked block, including the fast and slow alternatives. The common anchor need not be zero. -/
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

def jointFee (cal : Calibration B) (N L R M Y : ℝ) :=
  max (M+2*allowance cal N L R)
    (slowFee B (Centres.massC cal * R) (Centres.unit cal) (radialConstant cal * L) M Y)

lemma joint (cur : Curvature B) (fit : duration P Q ≤ B.T)
    (ne : i₀ ≠ j₀) (x : cal.Applies (Centres.l T s(i₀,j₀))) (y : cal.Applies (rgt T s(i₀,j₀)))
    (r : 0 ≤ R) (p : primary (Centres.l T s(i₀,j₀)) ≤ R) (q : primary (rgt T s(i₀,j₀)) ≤ R)
    (l : 0 < L) (m : 0 ≤ M) (a : 0 ≤ Y) (z : Stays P Q j₀ Y)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (zero : dy P Q i₀ j₀ s = 0) (start : dw P Q i₀ j₀ s = 0) :
    residual B P Q i₀ (jointFee cal n L R M Y) := by
  intro t ht u hu
  by_cases low : (Centres.l T s(i₀,j₀)).initialScale ≤ L ∨ (rgt T s(i₀,j₀)).initialScale ≤ L
  · unfold primary at p q
    rw [T.l.size] at p
    rw [T.r.size] at q
    have ctl := control (T:=T) (e:=s(i₀,j₀))
      (Centres.good x T.l.size) (Centres.good y T.r.size) r p q
    exact (paired_difference cur fit (Centres.unit_pos cal).le m a z ne h h'
      (mul_nonneg (Centres.mass_pos cal).le r) ctl (radial_small T ne x y hs zero start low)
      hs zero start ht hu).trans (le_max_right ..)
  push Not at low
  exact ((norm_le_norm_sub_add ..).trans (add_le_add (h t ht u hu)
    (joint_fast T ne x y r p q l low.1.le low.2.le ht hu))).trans (le_max_left ..)

lemma angular {p : LocalTestParams} (T : Twin P Q) (fit : duration P Q ≤ B.T)
    (c : 0 ≤ C) (m : 0 ≤ M) (a : 0 ≤ Y)
    (y : Stays P Q i₀ Y) (z : Stays P Q j₀ Y) (ne : i₀ ≠ j₀)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (zero : dy P Q i₀ j₀ s = 0) (start : dw P Q i₀ j₀ s = 0)
    (whole : (∫ u in common P Q, |u-s| * T.K s(i₀,j₀) u) ≤ C)
    (tail : (∫ u in common P Q \ window p n (duration P Q) s, |u-s| * T.K s(i₀,j₀) u) ≤ hν p n) :
    residual B P Q i₀ (M+matchFee B p C M Y n) := by
  intro t ht u hu
  have a := bill_match T fit c m a y z ne h h' hs zero start whole tail
  exact (norm_le_norm_sub_add ..).trans (add_le_add (h t ht u hu)
    ((Restoration.bill_any T _ _ ht hu).trans a))

end
end CoulombR12.Restore
