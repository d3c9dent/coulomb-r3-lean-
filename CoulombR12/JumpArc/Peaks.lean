import CoulombR12.JumpArc.Distant

/-! A two-date height produces a truly separated date even when the pin is not a minimum. -/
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

lemma width (np : 0 < N) (qp : 0 < Q) (vp : 0 ≤ ν) (nn : 1 ≤ N)
    (hu : N^(-2*ν) ≤ (N*r^2*Q)⁻¹) :
    r ≤ Marks.wide N ν Q ∧ radius N Q ≤ Marks.wide N ν Q := by
  have wp := Marks.wide_pos (d:=ν) np qp
  refine ⟨le_of_sq_le_sq ?_ wp.le,le_mul_of_one_le_right
    (Marks.radius_pos np qp).le (Real.one_le_rpow nn vp)⟩
  rw [Marks.wide,mul_pow,radius_sq np qp,←Real.rpow_mul_natCast np.le]
  rw [show -2*ν = -(ν*(↑(2:ℕ):ℝ)) by push_cast;ring,Real.rpow_neg np.le] at hu
  by_cases z : r = 0
  · rw [z];simpa using (mul_nonneg (inv_nonneg.mpr (mul_pos np qp).le)
      (Real.rpow_pos_of_pos np (ν*(↑(2:ℕ):ℝ))).le)
  have q := (inv_le_inv₀ (by positivity) (by positivity)).mp hu
  rw [←div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact (by ring_nf at q ⊢;exact q)

lemma visits (s : ℝ) (f : Profile P e.left e.right) (nn : 1 ≤ P.N)
    (vp : 0 ≤ ν) (h : P.N^(-2*ν) ≤ f.ss) :
    ∃ t ∈ Icc 0 P.t₁, f.lag/2 ≤ |t-s| ∧
       P.r e.left e.right t ≤ Marks.wide P.N ν f.Q := by
  obtain ⟨t,ht,r,hr,u,w⟩ := f.second_peak ((Real.rpow_pos_of_pos P.hN _).trans_le h)
  have v := h.trans_eq w.symm
  by_cases m : f.lag/2 ≤ |t-s|
  · exact ⟨t,ht,m,(width P.hN f.hQ vp nn (v.trans (min_le_left ..))).1⟩
  refine ⟨r,hr,?_,(width P.hN f.hQ vp nn (v.trans (min_le_right ..))).1⟩
  linarith [abs_sub_le t s r,abs_sub_comm s r]

theorem secondary_arc (g : Center f C₇ s H)
    (st : P.t₁ ≤ T) (nn : 1 ≤ P.N) (vp : 0 ≤ ν) (h : P.N^(-2*ν) ≤ f.ss) :
    ∃ (k : Bool) (v : ℝ), Arc f s (s+PinDensity.duration T H k s) v H (slope f.c C₇) ∧
      f.lag/2 ≤ |v-s| ∧ P.r e.left e.right v ≤ Marks.wide P.N ν f.Q := by
  obtain ⟨t,h₁,h₂,h₃⟩ := visits s f nn vp h
  exact g.distant st h₁ h₂ h₃ (le_mul_of_one_le_right
    (Marks.radius_pos P.hN f.hQ).le (Real.one_le_rpow nn vp))

end
end CoulombR12.JumpArc
