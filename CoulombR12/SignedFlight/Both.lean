import CoulombR12.SignedFlight.Arc

/-! Physical individual comparison at the target time, including clipped incoming arcs. -/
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

structure Budget (f : Profile P e.left e.right) (G H c D : ℝ) : Prop where
  length : 0 < H
  pos : 0 ≤ D
  lower : 0 < c
  coarse : (2*G+f.K₂*pulseTheta P.N f.p f.Q*f.Q)*H ≤ D
  tail : 2*G+f.K₂/c*radius P.N f.Q ≤ D

lemma follow (ph : Actual F.base P) (sig : signal F.base e P.t₁ ≤ G)
    (l : Arc f s b t H c) (bd : Budget f G H c D)
    (r : Side e i j) (start₀ : start P i s b F.base z ≤ D) :
    ‖history P t i - F.toDensity.move s t z‖ ≤ error F.base.L0 * D := by
  have small (u : ℝ) (ht : u ∈ uIcc b t) :
      ‖∫ w in u..b, charge F.base P i w‖ ≤ D :=
    (apply_mass ph r sig (uIcc_subset_Icc l.mid l.last ht) l.mid).trans
      ((add_le_add le_rfl (l.tail bd.lower ht)).trans bd.tail)
  refine transfer ph l.pin l.last l.middle bd.length bd.pos ?_ ?_ (small t right_mem_uIcc) start₀
  · intro u h
    exact (apply_mass ph r sig (uIcc_subset_Icc l.pin l.last h) l.mid).trans
      ((add_le_add le_rfl (l.all h)).trans ((le_div_iff₀ bd.length).mpr bd.coarse))
  intro u h hu
  exact small u (inside h l.middle (l.short.trans hu.le))

theorem both (ph : Actual F.base P) (sig : signal F.base e P.t₁ ≤ G)
    (l : Arc f s b t H c) (bd : Budget f G H c D)
    (us : s ∈ Icc 0 K.T) (ub : b ∈ Icc 0 K.T) (eq : K.N = P.N)
    (v : K.v s = P.vRel e.left e.right s)
    (bound : ∫ u in min s b..max s b, ‖impulseError P e.left e.right K u‖ ≤ 2*C)
    (price : P.r e.left e.right s + (2*G+C) ≤ D) :
    ‖history P t e.left-F.toDensity.move s t (first P e s (K.v b))‖ ≤ error F.base.L0 * D ∧
    ‖history P t e.right-F.toDensity.move s t (second P e s (K.v b))‖ ≤ error F.base.L0 * D := by
  have g := half ph l.pin l.mid us ub eq bound
  rw [v] at g
  have a := starts ph sig l.pin l.mid le_rfl g
  exact ⟨follow ph sig l bd (Or.inl ⟨rfl,rfl⟩) (a.1.trans price),
    follow ph sig l bd (Or.inr ⟨rfl,rfl⟩) (a.2.trans price)⟩

end
end CoulombR12.SignedFlight
