import CoulombR12.ScatteredPair.Scale

/-! The first relevant visit on the specified side. The local profile rules out the intervening cell. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteredPair
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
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
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}
open CoreEstimate Scattering
variable {k : Bool}

def side (s t : ℝ) := decide (s ≤ t)

lemma before (g : Center f C₇ s H)
    (ht : t ∈ Icc 0 P.t₁) (far : f.lag/3 ≤ |t-s|)
    (d : P.r e.left e.right t ≤ r) (rp : radius P.N f.Q ≤ r)
    (small : r ≤ slope f.c C₇*(f.Q*(f.lag/3))) :
    ∃ v ∈ uIcc s t, Arc f s (s+direction (side s t) H) v H (slope f.c C₇) ∧
      f.lag/2 ≤ |v-s| ∧ P.r e.left e.right v ≤ r := by
  have l : f.lag < |t-s| := by
    by_contra! u
    have w := (f.radial_profile_at_pin g.date g.central t ht u).1
    exact (d.trans small).not_gt ((mul_lt_mul_of_pos_left
      ((mul_le_mul_of_nonneg_left far f.hQ.le).trans_lt
        (lt_add_of_pos_left _ f.p_pos)) g.pos).trans_le w)
  let b := s+direction (side s t) H
  have w : H ≤ |t-s| := g.small.trans ((half_le_self f.law.lp.le).trans l.le)
  have sh := g.short
  have mb : b ∈ uIcc s t ∧ |b-s| = H := by
    rcases le_or_gt s t with a|a
    · rw [abs_of_nonneg (sub_nonneg.mpr a)] at w
      simp only [b,direction,side,decide_eq_true a,↓reduceIte,
        uIcc_of_le a,add_sub_cancel_left,abs_of_pos sh,and_true]
      exact ⟨by linarith,by linarith⟩
    rw [abs_of_nonpos (sub_nonpos.mpr a.le)] at w
    simp only [b,direction,side,decide_eq_false a.not_ge,Bool.false_eq_true,↓reduceIte,
      uIcc_of_ge a.le,add_sub_cancel_left,abs_neg,abs_of_pos sh,and_true]
    exact ⟨by linarith,by linarith⟩
  obtain ⟨mb,db⟩ := mb
  have hb : b ∈ Icc 0 P.t₁ := uIcc_subset_Icc g.date ht mb
  have e₀ := g.near hb db.ge (db.le.trans (g.small.trans (half_le_self f.law.lp.le)))
  obtain ⟨v,hv,o,z⟩ := JumpArc.first_hit (f.r_cont.mono (uIcc_subset_Icc hb ht)) e₀
  have h := uIcc_subset_Icc hb ht hv
  have p : b ∈ uIcc s v ∧ v ∈ uIcc s t := by
    simp only [mem_uIcc] at mb hv ⊢
    grind
  refine ⟨v,p.2,⟨g.date,h,p.1,db.le,Or.inr z⟩,?_⟩
  rcases o with rfl|o
  · exact ⟨(half_le_self f.law.lp.le).trans l.le,d⟩
  refine ⟨?_,o.le.trans ((mul_le_of_le_one_left (Marks.radius_pos P.hN f.hQ).le g.low).trans rp)⟩
  by_contra! u
  exact o.le.not_gt (g.near h (db.ge.trans (SignedFlight.between mb hv))
    (u.le.trans (half_le_self f.law.lp.le)))

end
end CoulombR12.ScatteredPair
