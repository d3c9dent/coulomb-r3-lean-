import CoulombR12.RadialExample.Seed
import CoulombR12.RadialExample.Plateau

/-! Construction of a radial smooth solution with a strictly negative directional test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RadialExample
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Isometries (Invariant)
open Angular (spin Separated)
open Exceptional (axis axis_norm)
open Directional (Arc score integrand m)
open Radial (Inside)
variable {I : Initial} {f u : ℝ → R3}
set_option synthInstance.maxSize 8192

lemma flip_separated {p : PhasePoint → ℝ} (g : Separated p) : Separated (p ∘ Isometries.flip) := by
  intro z nz
  have k := g (Isometries.flip z) nz
  simpa only [Isometries.flip_apply,spin,norm_neg,inner_neg_right,neg_sq] using k

/-- A two-sided radial solution constructed using only forward existence and uniqueness. -/
lemma recover (I : Initial) (h : Invariant I.p) (k : Separated I.p)
    (P : Density T) (tp : 0 < T) (hp : P.f 0 = I.p) (le : T ≤ S) :
    ∃ J : Initial, Invariant J.p ∧ ∃ Q : Density S, Q.f 0 = J.p ∧
      ∀ t ∈ Icc 0 T, Q.f t = P.f (T-t) ∘ Isometries.flip := by
  let J := Isometries.backward I P tp hp
  have i := right_mem_Icc.mpr tp.le
  have u : Invariant (P.f 0) := by rwa [hp]
  have a : Invariant J.p := Isometries.flip_inv (Isometries.invariant P u i)
  have b : Separated J.p := flip_separated (p:=P.f T)
    (fun z ne => (Angular.transported u (by rwa [hp]) i ne).1)
  obtain ⟨Q,e⟩ := Angular.smooth_global J a b S
  exact ⟨J,a,Q,e,fun _ ht => Isometries.agrees P tp hp le e ht⟩

theorem reference :
    ∃ T : ℝ, 0 < T ∧ ∃ I : Initial, Invariant I.p ∧ ∃ P : Density T, P.f 0 = I.p ∧
      Directional.Negative P T := by
  obtain ⟨B,b⟩ := Angular.smooth_global datum valid.1 valid.2 1
  let r := B.c₀+1
  let L := r^3+1
  have e : B.c₀ < r := by unfold r; linarith
  have rp : 0 < r := lt_trans (zero_lt_one.trans_le B.hc₀) e
  have k : r^3 < L := by unfold L; linarith
  have lp := (pow_pos rp 3).trans k
  obtain ⟨P,hp⟩ := Angular.smooth_global datum valid.1 valid.2 (L+1)
  obtain ⟨I,h,Q,u,g⟩ := recover datum valid.1 valid.2 P (by positivity) hp
    (show L+1 ≤ L+1+L by linarith)
  refine ⟨_,by positivity,I,h,Q,u,test Q (by rwa [u]) rp e k ?_⟩
  intro t ht z ne
  have j : L+1-t ∈ Icc 0 (min (L+1) 1) :=
    ⟨sub_nonneg.mpr ht.2,le_min (sub_le_self _ (lp.le.trans ht.1)) (by linarith [ht.1])⟩
  rw [g t ⟨lp.le.trans ht.1,ht.2⟩,C11.overlap P B (hp.trans b.symm) _ j] at ne
  have q := B.jet.supp (L+1-t) ⟨j.1,j.2.trans (min_le_right _ _)⟩ (Isometries.flip z) ne
  exact (norm_fst_le (Isometries.flip z)).trans q

end
end CoulombR12.RadialExample
