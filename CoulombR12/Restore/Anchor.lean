import CoulombR12.Restore.Pair

/-! Comparability of the two initial scales at an arbitrary common measured anchor. -/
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

variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}

lemma scale_at (ne : i₀ ≠ j₀) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (s : ℝ) :
    let e := labels hn hc s(i₀,j₀)
    P.qScale e.left e.right s = P.qScale i₀ j₀ s := by
  dsimp only
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i₀,j₀) (by simpa using ne)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b]
  simp only [GroupSystem.qScale,GroupSystem.r,GroupSystem.vRel,
    norm_sub_rev (P.x j₀ s),norm_sub_rev (P.v j₀ s)]

lemma same_scale (T : Twin P Q) (ne : i₀ ≠ j₀)
    (x : cal.Applies (Centres.l T s(i₀,j₀))) (y : cal.Applies (rgt T s(i₀,j₀)))
    (hs : s ∈ common P Q) (zero : dy P Q i₀ j₀ s = 0) (start : dw P Q i₀ j₀ s = 0) :
    (Centres.l T s(i₀,j₀)).initialScale ≤ cal.Cq^2 * (rgt T s(i₀,j₀)).initialScale := by
  have sx : P.r i₀ j₀ s = Q.r i₀ j₀ s :=
    congrArg norm (sub_eq_zero.mp (edge_eq.symm.trans zero))
  have sv : P.vRel i₀ j₀ s = Q.vRel i₀ j₀ s := by
    unfold dw dv at start
    unfold GroupSystem.vRel
    apply sub_eq_zero.mp
    rw [← start]; abel
  have eq : P.qScale i₀ j₀ s = Q.qScale i₀ j₀ s := by
    rw [GroupSystem.qScale,GroupSystem.qScale,sx,sv,T.l.size,T.r.size]
  obtain ⟨F,q,_,_,c,_⟩ := x
  obtain ⟨G,g,_,_,r,_⟩ := y
  have f := (F.hq s (PinMoment.left hs)).1
  have j := (G.hq s (PinMoment.right hs)).2
  rw [c,q,scale_at ne,eq] at f
  rw [r,g,scale_at ne] at j
  have cp := zero_lt_one.trans_le cal.cq
  exact ((div_le_iff₀ cp).mp (f.trans j)).trans_eq (by ring)

def radialConstant (cal : Calibration B) := cal.C * (cal.H+1) * cal.Cq^2
lemma radial_pos (cal : Calibration B) : 0 < radialConstant cal := by
  unfold radialConstant; positivity [cal.Cp,cal.hp,cal.cq]

lemma radial_small (T : Twin P Q) (ne : i₀ ≠ j₀)
    (x : cal.Applies (Centres.l T s(i₀,j₀))) (y : cal.Applies (rgt T s(i₀,j₀)))
    (hs : s ∈ common P Q) (zero : dy P Q i₀ j₀ s = 0) (start : dw P Q i₀ j₀ s = 0)
    (low : (Centres.l T s(i₀,j₀)).initialScale ≤ L ∨ (rgt T s(i₀,j₀)).initialScale ≤ L)
    (u : ℝ) (hu : u ∈ common P Q) :
    ‖edgeX P i₀ j₀ u‖ ≤ radialConstant cal * L := by
  have c := same_scale T ne x y hs zero start
  obtain ⟨F,q,_,C₀,_,t,_,_,h⟩ := x
  have b : F.Q ≤ cal.Cq^2 * L := by
    rw [q]
    rcases low with l|l
    · exact l.trans (le_mul_of_one_le_left ((q ▸ F.hQ.le).trans l) (one_le_pow₀ cal.cq))
    exact c.trans (mul_le_mul_of_nonneg_left l (sq_nonneg _))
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

end
end CoulombR12.Restore
