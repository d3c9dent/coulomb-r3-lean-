import CoulombR12.SingleAnchor.Cancel

/-! A block initialized at time zero. Order the histories by their initial relative scales before splitting into the two speed ranges. -/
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

lemma radial (T : Twin P Q) (ne : i₀ ≠ j₀)
    (x : cal.Applies (Centres.l T s(i₀,j₀)))
    (ord : (Centres.l T s(i₀,j₀)).initialScale ≤ (rgt T s(i₀,j₀)).initialScale)
    (low : (Centres.l T s(i₀,j₀)).initialScale ≤ L ∨ (rgt T s(i₀,j₀)).initialScale ≤ L)
    (u : ℝ) (hu : u ∈ common P Q) :
    ‖edgeX P i₀ j₀ u‖ ≤ radialConstant cal * L := by
  obtain ⟨F,q,_,C₀,_,t,_,_,h⟩ := x
  have b : F.Q ≤ cal.Cq^2 * L := by
    rw [q]
    rcases low with l|l
    · exact l.trans (le_mul_of_one_le_left ((q ▸ F.hQ.le).trans l) (one_le_pow₀ cal.cq))
    exact (ord.trans l).trans (le_mul_of_one_le_left ((q ▸ F.hQ.le).trans (ord.trans l)) (one_le_pow₀ cal.cq))
  have pt := F.law.st.trans (t.trans_le B.hT_le_one)
  have h₀ := F.htau
  have m := PinMoment.left hu
  have a : |u-F.tau| ≤ 1 := abs_le.mpr
    ⟨by linarith only [m.1,h₀.2,pt], by linarith only [m.2,h₀.1,pt]⟩
  have p : F.p ≤ cal.H * F.Q := (div_le_iff₀ F.hQ).mp h
  change ‖diff (history P u) i₀ j₀‖ ≤ _
  rw [← Twin.norm_edge T.size T.l.one _ _ ne]
  refine (F.upper u m).trans ?_
  rw [C₀,radialConstant,mul_assoc _ (cal.Cq^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ cal.Cp.le
  change F.p + F.Q * |u-F.tau| ≤ _
  exact le_trans (by linarith only [p,mul_le_of_le_one_right F.hQ.le a] :
    F.p + F.Q * |u-F.tau| ≤ (cal.H+1)*F.Q) (mul_le_mul_of_nonneg_left b (by positivity [cal.hp]))

lemma residual_near (cur : Curvature B) (fit : duration P Q ≤ B.T)
    (ne : i₀ ≠ j₀) (x : cal.Applies (Centres.l T s(i₀,j₀))) (y : cal.Applies (rgt T s(i₀,j₀)))
    (r : 0 ≤ R) (p : primary (Centres.l T s(i₀,j₀)) ≤ R) (q : primary (rgt T s(i₀,j₀)) ≤ R)
    (l : 0 < L) (m : 0 ≤ M) (a : 0 ≤ Y) (z : Stays P Q j₀ Y)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (mm : M ≤ M₁) (start : distE P Q i₀ j₀ s + 2*M ≤ 2*M₁)
    (ord : (Centres.l T s(i₀,j₀)).initialScale ≤ (rgt T s(i₀,j₀)).initialScale) :
    residual B P Q i₀ (jointFee cal n L R M₁ Y) := by
  intro t ht u hu
  by_cases low : (Centres.l T s(i₀,j₀)).initialScale ≤ L ∨ (rgt T s(i₀,j₀)).initialScale ≤ L
  · unfold primary at p q
    rw [T.l.size] at p
    rw [T.r.size] at q
    have ctl := control (T:=T) (e:=s(i₀,j₀))
      (Centres.good x T.l.size) (Centres.good y T.r.size) r p q
    exact (cancel cur fit (Centres.unit_pos cal).le m a z ne h h'
      (mul_nonneg (Centres.mass_pos cal).le r) ctl (radial T ne x ord low)
      hs mm start ht hu).trans (le_max_right ..)
  push Not at low
  exact ((norm_le_norm_sub_add ..).trans (add_le_add ((h t ht u hu).trans mm)
    (joint_fast T ne x y r p q l low.1.le low.2.le ht hu))).trans (le_max_left ..)

end
end CoulombR12.SingleAnchor
