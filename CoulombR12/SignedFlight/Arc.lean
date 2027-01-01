import CoulombR12.SignedFlight.Velocity

/-! Tail mass estimates on the truncated interval, valid in either time direction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SignedFlight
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

variable {f : Profile P e.left e.right} {c : ℝ}

lemma inside (hx : u ∈ uIcc s t) (hy : b ∈ uIcc s t)
    (near : |b-s| ≤ |u-s|) : u ∈ uIcc b t := by
  rcases le_total s t with a|a
  · rw [uIcc_of_le a] at hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg (sub_nonneg.mpr hy.1)] at near
    rw [uIcc_of_le hy.2]
    exact ⟨by linarith,hx.2⟩
  rw [uIcc_of_ge a] at hx hy
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr hy.2)] at near
  rw [uIcc_of_ge hy.1]
  exact ⟨hx.1,by linarith⟩

lemma between (hb : b ∈ uIcc s t) (hx : u ∈ uIcc b t) : |b-s| ≤ |u-s| := by
  rcases le_total s t with a|a
  · rw [uIcc_of_le a] at hb
    rw [uIcc_of_le hb.2] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hb.1),abs_of_nonneg (sub_nonneg.mpr (hb.1.trans hx.1))]
    exact sub_le_sub_right hx.1 s
  rw [uIcc_of_ge a] at hb
  rw [uIcc_of_ge hb.1] at hx
  rw [abs_of_nonpos (sub_nonpos.mpr hb.2),abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hb.2))]
  linarith [hx.2]

structure Arc (f : Profile P e.left e.right) (s b t H c : ℝ) : Prop where
  pin : s ∈ Icc 0 P.t₁
  last : t ∈ Icc 0 P.t₁
  middle : b ∈ uIcc s t
  short : |b-s| ≤ H
  far : b = t ∨ ∀ u ∈ uIcc b t, c*radius P.N f.Q ≤ P.r e.left e.right u

lemma Arc.mid (l : Arc f s b t H c) : b ∈ Icc 0 P.t₁ :=
  uIcc_subset_Icc l.pin l.last l.middle

lemma Arc.tail (l : Arc f s b t H c) (cp : 0 < c) (ht : u ∈ uIcc b t) :
    mass P e.left e.right (uIcc u b) ≤ f.K₂/c * radius P.N f.Q := by
  have np := P.hN
  have qp := f.hQ
  have rp := Marks.radius_pos np qp
  rcases l.far with eq|lo
  · rw [eq,uIcc_self,Set.mem_singleton_iff] at ht
    simp [ht,eq,mass]
    positivity [f.pos₂]
  have sub := uIcc_subset_uIcc ht (left_mem_uIcc (a:=b) (b:=t))
  refine (f.law.cutoff (mul_pos cp rp) measurableSet_Icc (sub.trans
    (uIcc_subset_Icc l.mid l.last)) (fun x hx => lo x (sub hx))).2.trans_eq ?_
  change f.K₂ * pulseTheta P.N (c*radius P.N f.Q) f.Q * f.Q = _
  unfold pulseTheta
  have a := radius_sq np qp
  field_simp at a ⊢
  linear_combination -f.K₂ * a

lemma Arc.all (l : Arc f s b t H c) (ht : u ∈ uIcc s t) :
    mass P e.left e.right (uIcc u b) ≤ f.K₂ * pulseTheta P.N f.p f.Q * f.Q := by
  have sub := uIcc_subset_Icc (uIcc_subset_Icc l.pin l.last ht) l.mid
  exact (setIntegral_mono_set (f.law.integrable 2)
    (Eventually.of_forall fun r => by positivity [P.hN]) sub.eventuallySubset).trans f.law.total.2

end
end CoulombR12.SignedFlight
