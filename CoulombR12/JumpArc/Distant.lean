import CoulombR12.JumpArc.Incoming

/-! A distant encounter truncated at first entry into the natural radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpArc
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}

open KeplerVolume (clock)

lemma target_date (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hp : 0 < H) (d : H ≤ |t-s|) :
    ∃ k : Bool, s+PinDensity.duration T H k s ∈ uIcc s t ∧ |s+PinDensity.duration T H k s-s| = H := by
  have y : clock T s = s := by rw [clock,max_eq_left hs.1,min_eq_right hs.2]
  rcases le_total s t with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at d
    refine ⟨true,?_⟩
    simp only [PinDensity.duration,↓reduceIte,y,min_eq_left (d.trans (sub_le_sub_right ht.2 s)),
      uIcc_of_le l,add_sub_cancel_left,abs_of_pos hp,and_true]
    exact ⟨le_add_of_nonneg_right hp.le,by linarith⟩
  rw [abs_of_nonpos (sub_nonpos.mpr l),neg_sub] at d
  refine ⟨false,?_⟩
  simp only [PinDensity.duration,Bool.false_eq_true,↓reduceIte,y,min_eq_left (d.trans (sub_le_self _ ht.1)),
    uIcc_of_ge l,add_sub_cancel_left,abs_neg,abs_of_pos hp,and_true]
  exact ⟨by linarith,by linarith⟩

lemma Center.distant (g : Center f C₇ s H)
    (st : P.t₁ ≤ T) (ht : t ∈ Icc 0 P.t₁) (far : f.lag/2 ≤ |t-s|)
    (d : P.r e.left e.right t ≤ r) (rp : radius P.N f.Q ≤ r) :
    ∃ (k : Bool) (v : ℝ), Arc f s (s+PinDensity.duration T H k s) v H (slope f.c C₇) ∧
      f.lag/2 ≤ |v-s| ∧ P.r e.left e.right v ≤ r := by
  have sub : Icc 0 P.t₁ ⊆ Icc 0 T := Icc_subset_Icc_right st
  obtain ⟨k,mb,db⟩ := target_date (sub g.date) (sub ht) g.short (g.small.trans far)
  let b := s+PinDensity.duration T H k s
  have hb : b ∈ Icc 0 P.t₁ := uIcc_subset_Icc g.date ht mb
  have e₀ := g.near hb db.ge (db.le.trans (g.small.trans (half_le_self f.law.lp.le)))
  obtain ⟨v,hv,o,z⟩ := first_hit (f.r_cont.mono (uIcc_subset_Icc hb ht)) e₀
  have h := uIcc_subset_Icc hb ht hv
  have p : b ∈ uIcc s v := by
    rcases le_total s t with a|a
    · rw [uIcc_of_le a] at mb
      rw [uIcc_of_le mb.2] at hv
      exact mem_uIcc.mpr (Or.inl ⟨mb.1,hv.1⟩)
    rw [uIcc_of_ge a] at mb
    rw [uIcc_of_ge mb.1] at hv
    exact mem_uIcc.mpr (Or.inr ⟨hv.2,mb.2⟩)
  refine ⟨k,v,⟨g.date,h,p,db.le,Or.inr z⟩,?_⟩
  rcases o with rfl|o
  · exact ⟨far,d⟩
  refine ⟨?_,o.le.trans ((mul_le_of_le_one_left (Marks.radius_pos P.hN f.hQ).le g.low).trans rp)⟩
  by_contra! w
  exact o.le.not_gt (g.near h (db.ge.trans (SignedFlight.between mb hv))
    (w.le.trans (half_le_self f.law.lp.le)))

end
end CoulombR12.JumpArc
