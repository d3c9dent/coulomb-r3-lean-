import CoulombR12.RetainedForce.Width
import CoulombR12.RetainedForce.Component
import CoulombR12.CoreForce.Side

/-! A full quarter-power core uses QH² rather than QH. Kepler existence requires only the measured nonzero separation. -/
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

structure Data (cal : Calibration B) (f : Profile P e.left e.right) (C₇ s H G : ℝ) :
    Prop extends Match cal f, Center f C₇ s H where
  actual : Actual B P
  width_le : H ≤ 1
  second_order : f.Q*H^2 ≤ radius P.N f.Q
  minimum : f.p ≤ radius P.N f.Q
  radius_le : radius P.N f.Q ≤ G
  signal_le : signal B e P.t₁ ≤ G
  smallness : inner cal C₇ * G < slope cal.c C₇ * f.Q / 2

theorem data (m : Match cal f) (ph : Actual B P) (date : s ∈ Icc 0 P.t₁)
    (central : P.r e.left e.right s ≤ C₇*f.p)
    (high : 1 ≤ f.Dscale)
    (short : width P.N f.Q ≤ min 1 (f.lag/2))
    (ext : 0 ≤ G) (sig : signal B e P.t₁ ≤ G)
    (sm : inner cal C₇ * (G + radius P.N f.Q) < slope cal.c C₇ * f.Q / 2) :
    Data cal f C₇ s (width P.N f.Q) (G + radius P.N f.Q) := by
  have h := width_pos P.hN f.hQ
  have v := width_sq P.hN f.hQ
  have r := Marks.radius_pos P.hN f.hQ
  have l := le_min_iff.mp short
  have u : radius P.N f.Q ≤ f.Q * width P.N f.Q := by
    rw [←v,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h.le l.1) f.hQ.le
  refine ⟨m,⟨date,central,l.2,u⟩,ph,l.1,v.le,?_,le_add_of_nonneg_left ext,
    sig.trans (le_add_of_nonneg_right r.le),sm⟩
  rw [f.relations.1]
  exact div_le_self r.le (Real.one_le_sqrt.mpr high)

structure OrbitAt (B : VlasovBackground) (e : LocalEdge P) (s : ℝ) (K : KeplerSolution) : Prop where
  total : K.T = B.T
  count : K.N = P.N
  anchor : K.z s = P.x e.left s - P.x e.right s
  speed : K.v s = P.vRel e.left e.right s

variable (d : Data cal f C₇ s H G)
include d

lemma Data.cp : 0 < slope cal.c C₇ := slope_pos cal.cp (zero_le_one.trans d.toCenter.one)
lemma Data.gp : 0 < G := (Marks.radius_pos P.hN f.hQ).trans_le d.radius_le

lemma orbit : ∃ K, OrbitAt B e s K := by
  have p := f.hsep s d.date
  have h : s ∈ Icc 0 B.T := ⟨d.date.1,d.date.2.trans d.actual.stop⟩
  obtain ⟨K,t,n,x,v⟩ := KeplerSolution.exists_from_pin P.hN h
    (show P.x e.left s - P.x e.right s ≠ 0 from norm_pos_iff.mp p) (P.vRel e.left e.right s)
  exact ⟨K,t,n,x,v⟩

end
end CoulombR12.RetainedForce
