import CoulombR12.RetainedForce.Error
import CoulombR12.RetainedForce.Law

/-! Both orientations at once, for the same fixed Borel plan. The comparison flow can be started at any true phase and run in either time direction. -/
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

open Returns (Force)
open CoreForce (orient Follows follow growth residual_le)
open Prescribed (Point)
open KeplerVolume (state)

def constant (B : VlasovBackground) (cal : Calibration B) (C₇ c : ℝ) :=
  growth B * (2+charge cal C₇ c)

def Plan (N T c p q : ℝ) (g : Point × ℝ → R3) : Prop :=
  Measurable g ∧
    ∀ K : KeplerSolution, K.T = T → K.N = N → ∀ s ∈ Icc 0 K.T, ∀ t : ℝ,
      g ((s,state K s),t) = force K s c p q t

variable {cal₁ : Calibration F.base} {g : Point × ℝ → R3}

theorem pinforce (d : Data cal₁ f C₇ s H G) (v : Bin f C₇ c p q) (cap : f.ss ≤ 1)
    (rule : Plan P.N T c p q g) :
    ∃ U : Force T,
      (∀ t : ℝ, U.g t = g ((s,history P s e.left-history P s e.right),t)) ∧
      U.cost ≤ 8/c^2 * (f.Q * Real.sqrt (f.Dscale / effective P.N f.Q)) ∧
      Follows F P e.left U (constant F.base cal₁ C₇ c * G) ∧
      Follows F P e.right (orient true U) (constant F.base cal₁ C₇ c * G) := by
  obtain ⟨Y,l⟩ := CoreEstimate.extract d.actual d.signal_le d.gp.le
  obtain ⟨K,m⟩ := orbit d
  have me : K.T = T := m.total
  have ig : IntegrableOn (force K s c p q) (Icc 0 T) := by
    rw [←me]
    exact int ..
  let U : Force T := ⟨force K s c p q,ig⟩
  have x : state K s = history P s e.left-history P s e.right :=
    Prod.ext m.anchor m.speed
  have y := inside d m d.date
  refine ⟨U,fun t => ?_,?_,?_⟩
  · rw [←x,rule.2 K me m.count s y t]
  · have j := forceg y m.count v.cp v.pl v.ql
    change spent (force K s c p q) T ≤ _
    rwa [←me]
  have i := (SignedFlight.pair_cont d.actual e.left e.right).integrableOn_compact
    (μ:=volume) isCompact_Icc
  have j := U.int.mono_set (Icc_subset_Icc_right d.actual.stop)
  have z := error d l m v cap
  have w (s) (hs : s ∈ Icc 0 P.t₁) (t) (ht : t ∈ Icc 0 P.t₁) :=
    (CoreForce.difference i j hs ht).trans z
  have h : 0 ≤ 2*G+charge cal₁ C₇ c*G := by
    unfold charge
    positivity [d.gp,CoreEstimate.inner_pos cal₁ d.toCenter.one,d.cp,cal₁.pos2]
  rw [constant,mul_assoc,add_mul]
  constructor
  · exact follow d.actual h (residual_le d.actual d.signal_le (j:=e.right)
      (Or.inl ⟨rfl,rfl⟩) w)
  refine follow d.actual h (residual_le d.actual d.signal_le (j:=e.left)
    (Or.inr ⟨rfl,rfl⟩) ?_)
  intro x hx y hy
  have rev (u) : bulkPairForce P e.right e.left u = -bulkPairForce P e.left e.right u := by
    rw [bulkPairForce,bulkPairForce,←neg_sub (P.x e.left u),coulombK_neg,smul_neg]
  simp only [orient,↓reduceIte,rev,intervalIntegral.integral_neg,neg_sub_neg]
  rw [norm_sub_rev]
  exact w x hx y hy

end
end CoulombR12.RetainedForce
