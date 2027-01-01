import CoulombR12.Restore.Pair

/-! Impulse on any subinterval. Fast joint marks and all deleted marks use the same bound. -/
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

theorem impulse (p : Physical P) (hn : 3 ≤ n) (ne : i₀ ≠ j₀)
    (x : cal.Applies (labels hn p.one s(i₀,j₀)))
    (m : 0 ≤ M) (peakBound : primary (labels hn p.one s(i₀,j₀)) ≤ M)
    (hs : s ∈ Icc 0 P.t₁) (ht : u ∈ Icc 0 P.t₁) :
    ‖∫ t in s..u, single P i₀ j₀ t‖ ≤
      cal.K2 * Passages.radius n (labels hn p.one s(i₀,j₀)).initialScale * Real.sqrt M := by
  let e := labels hn p.one s(i₀,j₀)
  have g := Centres.good x p.size
  have i := (one_cont p i₀ j₀).integrableOn_compact (μ:=volume) isCompact_Icc
  have norm_eq : (fun t => ‖single P i₀ j₀ t‖) =
      (fun t => ((n:ℝ)*Repeat.radius e t^2)⁻¹) := by
    funext t
    rw [Restoration.single,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),norm_coulombK,
      mul_inv,Twin.norm_edge _ _ _ _ ne]
    rfl
  have h := cost_on (uIcc_subset_Icc hs ht) measurableSet_Icc i i.norm (fun _ _ => le_rfl)
  change _ ≤ ∫ t in Icc 0 P.t₁, ‖single P i₀ j₀ t‖ at h
  rw [norm_eq] at h
  unfold primary at peakBound
  rw [p.size] at peakBound
  exact h.trans (g.law.cellmass m measurableSet_Icc (Subset.refl _)
    (fun _ hv => (g.law.maximum hv).trans peakBound)).2.1

def allowance (cal : Calibration B) (N L M : ℝ) :=
  cal.K2 * Passages.radius N L * Real.sqrt M

lemma allowance_mono {N L' M' : ℝ} (_n : 0 ≤ N) (l : 0 < L) (h : L ≤ L') (m : M ≤ M') :
    allowance cal N L' M ≤ allowance cal N L M' := by
  unfold allowance Passages.radius
  have := cal.pos2
  have := l.trans_le h
  gcongr

lemma joint_fast (T : Twin P Q) (ne : i₀ ≠ j₀)
    (x : cal.Applies (Centres.l T s(i₀,j₀))) (y : cal.Applies (rgt T s(i₀,j₀)))
    (m : 0 ≤ M) (a : primary (Centres.l T s(i₀,j₀)) ≤ M) (b : primary (rgt T s(i₀,j₀)) ≤ M)
    (l : 0 < L) (h : L ≤ (Centres.l T s(i₀,j₀)).initialScale)
    (k : L ≤ (rgt T s(i₀,j₀)).initialScale)
    (hs : s ∈ common P Q) (ht : u ∈ common P Q) :
    ‖∫ t in s..u, kick P Q i₀ j₀ t‖ ≤ 2*allowance cal n L M := by
  have sp := (uIcc_subset_Icc hs ht).trans PinMoment.left
  have sq := (uIcc_subset_Icc hs ht).trans PinMoment.right
  unfold Restoration.kick
  rw [intervalIntegral.integral_sub ((one_cont T.l i₀ j₀).mono sp).intervalIntegrable
    ((one_cont T.r i₀ j₀).mono sq).intervalIntegrable,two_mul]
  apply (norm_sub_le ..).trans
  exact add_le_add
    ((impulse T.l T.size ne x m a (PinMoment.left hs) (PinMoment.left ht)).trans
      (allowance_mono (by positivity) l h le_rfl))
    ((impulse T.r T.size ne y m b (PinMoment.right hs) (PinMoment.right ht)).trans
      (allowance_mono (by positivity) l k le_rfl))

end
end CoulombR12.Restore
