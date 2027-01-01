import CoulombR12.PhysicalClamp.Accuracy
import CoulombR12.Rays.Band

/-! Specialization to an actual prefix satisfying the unmarked test rules. This uses the original bulk and trace bound and the central time law. -/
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
open CoulombR12.Tree (μ₁ ι₀)
open UnmarkedTable (fixedP)
open ClampedField (Scale ValidChange)
open CoreForce (orient Follows)
open Returns (Force)

open CoulombR12.Tree (μ₀)

def centralFactor (cal : Calibration B) (M : ℝ) := 1+cal.C*(1+M)
def cutoffFactor (cal : Calibration B) (M : ℝ) := slope cal.c (centralFactor cal M)/2

lemma factor (cal : Calibration B) (mn : 0 ≤ M) :
    1 ≤ centralFactor cal M ∧ 0 < cutoffFactor cal M := by
  have j : 1 ≤ centralFactor cal M := le_add_of_nonneg_right (by positivity [cal.Cp])
  exact ⟨j,half_pos (slope_pos cal.cp (zero_le_one.trans j))⟩

lemma actual {Ω : Type} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
    (h : IsPhysicalSystem B S w s P) : Actual B P := by
  refine ⟨?_,h.2.2.2.1.le.trans h.2.1,_,_,S,w,s,h⟩
  obtain ⟨_,_,z,_,j,_,o,f,b,_,v,_⟩ := h
  exact ⟨z,j,o,f,b,v⟩

/-- In the large-speed regime the two clamped comparisons are uniformly accurate
at the actual central observation (also for negative sheared dates). The threshold
precedes the sample, its history, the edge, the date and the two dyadic bins. -/
theorem physical (F : FlowData a T) (cal : Calibration F.base) (A : Graph.Settings)
    (M β γ C ε : ℝ) (mn : 0 ≤ M) (cg : γ < 2*μ₁) (cn : 0 ≤ C)
    (ep : 0 < ε) (ψ : A.ψ/1000 ≤ μ₀/2) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {e : LocalEdge P}
      {Ω : Type} [MeasurableSpace Ω] {S : CharacteristicSample F.base n Ω} {w : Ω}
      {v t : ℝ} {Λ : Finset ℝ} {p : LocalTestParams} {d K : ℝ},
      Marks.Data F.base S w v P β γ A.A C A.Tbar →
      Dates.Ready cal A p Λ d K P →
      Isolated F.base e A.ε → ¬Marks.marked F.base A.ψ e →
      P.N^μ₀ ≤ Dates.mass F.base A e → P.N^(-32*μ₁) ≤ 2*e.initialScale →
      angle e ≤ P.N^(-2*ι₀) → Marks.low e F.base.T A.Tbar A.A (2*μ₁) →
      t ∈ Dates.band e M → t ≤ P.t₁ →
      ∀ R : Scale, R.n = P.N → R.c = cutoffFactor cal M →
      impact e ≤ 2*R.p → R.p ≤ impact e → e.initialScale ≤ 2*R.q → R.q ≤ e.initialScale →
      Accurate F P e (max t 0) ε R := by
  obtain ⟨one,cp⟩ := factor cal mn
  have l := acc F cal A _ _ (Marks.constant F.base β) ε one cp
    (Marks.const_pos _ _).le ep ψ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually l,
    Marks.margin (show 0 < 2*μ₁ by positivity [CyclePowers.positive]) cg cn A.ap]
    with n k g P e Ω inst S w v t Λ p d K u h iso un heavy high ang low band stop R rn rc pl pu ql qu
  have ph := actual u.physical
  rw [←ph.ph.size] at k g
  have ap := h.cert e iso
  have off := h.test.unmarked u.physical iso un ap h.jump
  have st := max_le stop ph.ph.nn
  obtain ⟨f,m⟩ := CoreEstimate.match_of ap
  have cent : P.r e.left e.right (max t 0) ≤ centralFactor cal M*f.p := by
    exact (Rays.bound ap band st).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) f.p_pos.le)
  have sig := u.signal_bound g e low
  rw [←m.speed] at high ql qu
  refine k rfl m ph ⟨le_max_right ..,st⟩ cent heavy high ang off sig R rn rc ?_
  exact ⟨R.hc,by rw [rc,m.lower];exact le_rfl,pl,pu,ql,qu⟩

end
end CoulombR12.PhysicalClamp
