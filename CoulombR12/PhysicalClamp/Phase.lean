import CoulombR12.PhysicalClamp.Error

/-! Both prescribed members follow the true physical history, in either time direction, using exactly the positive part of the smooth comparison. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalClamp
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
open JumpArc (slope slope_pos Center)
open CoreEstimate (Match Motion ActualPair inner mulK discrepancy coeff perturb)
open SignedFlight (impulseError)
open Prescribed (spent distance)
variable {n : ℕ} {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P}
    {F : FlowData a T} {B : VlasovBackground} {C₇ : ℝ}
    {f : Profile P e.left e.right} {cal : Calibration B}
attribute [local irreducible] Density.move Returns.Force.go

open RetainedForce
open Returns (Force)
open CoreForce (orient Follows follow growth residual_le)
open ClampedField (Scale)

def constant (S : VlasovBackground) (cal : Calibration S) (C₇ c : ℝ) :=
  growth S * (2+debit cal C₇ c)

variable {cal₁ : Calibration F.base}

theorem phase (d : Data cal₁ f C₇ s H G) (R : Scale) (h : R.small ≤ 1/4)
    (rn : R.n = P.N) (v : Bin f C₇ R.c R.p R.q) (cap : f.ss ≤ 1) :
    ∃ U : Force T,
      (∀ t : ℝ, U.g t = R.B F.origin.2 (P.x e.left s-P.x e.right s) h s t
        (P.vRel e.left e.right s)) ∧
      U.cost ≤ 2*R.impulse ∧
      Follows F P e.left U (constant F.base cal₁ C₇ R.c * G) ∧
      Follows F P e.right (orient true U) (constant F.base cal₁ C₇ R.c * G) := by
  obtain ⟨Y,l⟩ := CoreEstimate.extract d.actual d.signal_le d.gp.le
  obtain ⟨K,m⟩ := orbit d
  have me : K.T = T := m.total
  have ig : IntegrableOn (B R h K s) (Icc 0 T) := by
    rw [←me]
    exact B_int ..
  let U : Force T := ⟨B R h K s,ig⟩
  have same (t : ℝ) : U.g t = R.B F.origin.2 (P.x e.left s-P.x e.right s) h s t
      (P.vRel e.left e.right s) := by
    change B R h K s t = _
    rw [B,←m.anchor,←m.speed]
    congr 1
  refine ⟨U,same,?_,?_⟩
  · have y : s ∈ Icc 0 T := ⟨d.date.1,d.date.2.trans d.actual.stop⟩
    rw [Force.cost,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le F.origin.2]
    simp_rw [same]
    exact (R.cycle_force F.origin.2 _ h le_rfl y _).1
  have i := (SignedFlight.pair_cont d.actual e.left e.right).integrableOn_compact
    (μ:=volume) isCompact_Icc
  have j := U.int.mono_set (Icc_subset_Icc_right d.actual.stop)
  have z := error d l m R h rn v cap
  have w (s) (hs : s ∈ Icc 0 P.t₁) (t) (ht : t ∈ Icc 0 P.t₁) :=
    (CoreForce.difference i j hs ht).trans z
  have hd : 0 ≤ 2*G+debit cal₁ C₇ R.c*G := by
    unfold debit
    positivity [d.gp,CoreEstimate.inner_pos cal₁ d.toCenter.one,d.cp,cal₁.pos2]
  rw [constant,mul_assoc,add_mul]
  constructor
  · exact follow d.actual hd (residual_le d.actual d.signal_le (j:=e.right)
      (Or.inl ⟨rfl,rfl⟩) w)
  refine follow d.actual hd (residual_le d.actual d.signal_le (j:=e.left)
    (Or.inr ⟨rfl,rfl⟩) ?_)
  intro x hx y hy
  have rev (u) : bulkPairForce P e.right e.left u = -bulkPairForce P e.left e.right u := by
    rw [bulkPairForce,bulkPairForce,←neg_sub (P.x e.left u),coulombK_neg,smul_neg]
  simp only [orient,↓reduceIte,rev,intervalIntegral.integral_neg,neg_sub_neg]
  rw [norm_sub_rev]
  exact w x hx y hy

end
end CoulombR12.PhysicalClamp
