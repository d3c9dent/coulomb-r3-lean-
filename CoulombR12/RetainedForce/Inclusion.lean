import CoulombR12.RetainedForce.Core

/-! The accessible core stays inside the selected connected component. The constraint uses only the lower dyadic representatives. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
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
variable (d : Data cal f C₇ s H G)
    {Y : IsolatedPair} (l : ActualPair B e G Y)
    (m : OrbitAt B e s K)

structure Bin (f : Profile P e.left e.right) (C₇ c p q : ℝ) : Prop where
  cp : 0 < c
  cu : c ≤ slope f.c C₇/2
  pl : f.p ≤ 2*p
  pu : p ≤ f.p
  ql : f.Q ≤ 2*q
  qu : q ≤ f.Q

lemma Bin.pp (i : Bin f C₇ c p q) : 0 < p := by linarith [i.pl,f.p_pos]
lemma Bin.qp (i : Bin f C₇ c p q) : 0 < q := by linarith [i.ql,f.hQ]

include d l m in
lemma safe_core (i : Bin f C₇ c p q) :
    available P.t₁ s H ⊆ safe K s c p q := by
  intro t ht
  refine ⟨⟨ht.1.1,ht.1.2.trans (d.actual.stop.trans_eq m.total.symm)⟩,?_⟩
  have k := (core d l m).1 t ht
  have lo : slope f.c C₇ * (f.p+f.Q*|t-s|) ≤ P.r e.left e.right t :=
    (f.radial_profile_at_pin d.date d.central t ht.1
      ((displacement ht).trans (d.small.trans (half_le_self f.law.lp.le)))).1
  have p₁ : P.r e.left e.right t ≤ ‖(P.x e.left t-P.x e.right t)-K.z t‖+‖K.z t‖ :=
    norm_le_norm_sub_add ..
  have a := add_le_add i.pu (mul_le_mul_of_nonneg_right i.qu (abs_nonneg (t-s)))
  exact (mul_le_mul i.cu a (by positivity [i.pp,i.qp]) (i.cp.le.trans i.cu)).trans
    (by linarith only [k,p₁,lo])

include d l m in
theorem retained (i : Bin f C₇ c p q) :
    available P.t₁ s H ⊆ keep K s c p q := by
  have mem := pin_mem d.date d.short.le
  intro t ht
  apply seg.mpr
  exact (fun u hu => safe_core d l m i
    ⟨uIcc_subset_Icc mem.1 ht.1 hu,uIcc_subset_Icc mem.2 ht.2 hu⟩)

end
end CoulombR12.RetainedForce
