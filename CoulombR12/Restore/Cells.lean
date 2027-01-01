import CoulombR12.Response.Coordinates
import CoulombR12.Restore.Chain
import CoulombR3.Section3.RestorePair

/-! On a truncated common cell the first moment has an absolute bound. Clipping its centre keeps the bounded background part uniform. -/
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

def slice (B : VlasovBackground) (P Q : GroupSystem n) (k : ℕ) :=
  common P Q ∩ block (cell B.T B.L0) k

structure CellControl (B : VlasovBackground) (T : Twin P Q) (e : Sym2 (Fin n))
    (M C : ℝ) : Prop where
  mass : (∫ u in common P Q, T.K e u) ≤ M
  moment : ∀ k, ∃ z, (∫ u in slice B P Q k, |u-z| * T.K e u) ≤ C

theorem control
    (x : Centres.Good cal n P.t₁ (Centres.l T e).initialScale (Repeat.radius (Centres.l T e)))
    (y : Centres.Good cal n Q.t₁ (rgt T e).initialScale (Repeat.radius (rgt T e)))
    (m : 0 ≤ M)
    (p : peak n (Centres.l T e).initialScale (Repeat.radius (Centres.l T e)) P.t₁ ≤ M)
    (q : peak n (rgt T e).initialScale (Repeat.radius (rgt T e)) Q.t₁ ≤ M) :
    CellControl B T e (Centres.massC cal * M) (Centres.unit cal) := by
  refine ⟨Restoration.mass_real T e (by positivity [Centres.mass_pos cal]) ?_,
    Centres.uniform x y (min_le_left ..) (min_le_right ..)⟩
  apply (Diagonal.kernel_mass T.l.positive (x.sub (min_le_left P.t₁ Q.t₁))
    (y.sub (min_le_right P.t₁ Q.t₁))).trans
  apply ENNReal.ofReal_le_ofReal
  unfold Centres.massC
  linarith only [x.mass (min_le_left P.t₁ Q.t₁) m p,y.mass (min_le_right P.t₁ Q.t₁) m q]

lemma clamp (h : 0 ≤ L) (z : ℝ) :
    ∃ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, |t-r| ≤ |t-z| := by
  rcases le_total z 0 with b|b
  · refine ⟨0,⟨le_rfl,h⟩,fun t ht => ?_⟩
    rw [sub_zero,abs_of_nonneg ht.1]; exact le_trans (by linarith : t ≤ t-z) (le_abs_self _)
  rcases le_total z L with d|d
  · exact ⟨z,⟨b,d⟩,fun _ _ => le_rfl⟩
  refine ⟨L,⟨h,le_rfl⟩,fun t ht => ?_⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_sub_comm t]
  exact (sub_le_sub_right d _).trans (le_abs_self _)

lemma in_slice (h : CellControl B T e M C) (fit : duration P Q ≤ B.T)
    (hs : s ∈ slice B P Q k) (ht : t₀ ∈ slice B P Q k) :
    (∫ u in uIcc s t₀, 2*T.K e u+B.L0) ≤ 2*M+B.L0 ∧
    ∃ z, (∫ u in uIcc s t₀, |u-z| * (2*T.K e u+B.L0)) ≤ 2*C+B.L0 := by
  have al := fit.trans B.hT_le_one
  have sub := uIcc_subset_Icc hs.1 ht.1
  have sub' : uIcc s t₀ ⊆ slice B P Q k :=
    subset_inter sub (uIcc_subset_Icc hs.2 ht.2)
  constructor
  · simpa only [one_mul] using inflate T e B.L0 B.hL0 al sub (g:=fun _ => 1)
      continuousOn_const (fun _ _ => ⟨zero_le_one,le_rfl⟩) (M:=M) (by simpa using h.mass)
  obtain ⟨z,mom⟩ := h.moment k
  obtain ⟨r,hr,sz⟩ := clamp T.ha z
  have a : ContinuousOn (fun t => |t-z| * T.K e t) (common P Q) :=
    (continuousOn_id.sub continuousOn_const).abs.mul (K_cont T e)
  have j := (a.integrableOn_compact (μ:=volume) isCompact_Icc)
  have m : (∫ u in uIcc s t₀, |u-z| * T.K e u) ≤ C := by
    apply le_trans _ mom
    apply setIntegral_mono_set (j.mono_set (show slice B P Q k ⊆ common P Q from inter_subset_left))
      _ (Eventually.of_forall sub')
    exact ae_restrict_of_forall_mem (measurableSet_Icc.inter measurableSet_Icc)
      (fun u hu => mul_nonneg (abs_nonneg _) (K_nonneg T e hu.1))
  refine ⟨r,?_⟩
  have ci : ContinuousOn (fun t => |t-r| * (2*T.K e t+B.L0)) (common P Q) :=
    (continuousOn_id.sub continuousOn_const).abs.mul
      ((continuousOn_const.mul (K_cont T e)).add continuousOn_const)
  have jc : IntegrableOn (fun _ => B.L0) (uIcc s t₀) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have b : (∫ u in uIcc s t₀, B.L0) ≤ B.L0 := by
    refine (Restoration.restrict sub continuousOn_const (fun _ _ => B.hL0)).trans ?_
    rw [show common P Q = Icc 0 (duration P Q) from rfl,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le T.ha, intervalIntegral.integral_const, smul_eq_mul,sub_zero]
    exact mul_le_of_le_one_left B.hL0 al
  apply le_trans (setIntegral_mono_on ((ci.integrableOn_compact isCompact_Icc).mono_set sub)
    (((j.mono_set sub).const_mul 2).add jc) measurableSet_uIcc ?_)
  · simp only [Pi.add_apply,integral_add ((j.mono_set sub).const_mul 2) jc,integral_const_mul]
    linarith only [m,b]
  intro t ht'
  dsimp
  have o := mul_le_mul_of_nonneg_right (sz t (sub ht')) (K_nonneg T e (sub ht'))
  have f := mul_le_of_le_one_left B.hL0 (apart al hr (sub ht'))
  linarith only [o,f]

end
end CoulombR12.Restore
