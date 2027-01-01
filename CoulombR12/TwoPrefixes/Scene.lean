import CoulombR12.IndividualDetails.Event
import CoulombR12.Encounters.Width

/-! Use the same constants for both prefixes without changing their central times, physical masses, speeds or separate stopping horizons. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TwoPrefixes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages PulseDetails CoulombR3.Section2.Repeat
variable {n k : ℕ} {P : GroupSystem n} {Q : GroupSystem k}
  {e : LocalEdge P} {f : LocalEdge Q}
  {F : Profile P e.left e.right} {G : Profile Q f.left f.right}
  {B : VlasovBackground} {T Tbar A₀ K L Θ R ℓ H M A β W γ ε s t b d : ℝ}
  {J : Set ℝ} {a : Constants T}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

def ceiling (a : Constants T) := max 1 (max a.Θ a.K₂)

theorem ceiling_one (a : Constants T) : 1 ≤ ceiling a := le_max_left _ _

def scene {i j : Fin n} {F : Profile P i j} (h : Pulse a F) (eq : P.N = L) :
    Mixed.Scene L P.t₁ a.c (ceiling a) (P.r i j) where
  reg := ⟨F.r_cont,F.hsep⟩
  Q := F.Q
  τ := F.tau
  θ := pulseTheta P.N F.p F.Q
  lag := a.lag
  time := F.htau
  gap := a.lp
  speed := F.hQ
  nonneg := by unfold pulseTheta; positivity [P.hN,F.p_pos,F.hQ]
  cap := h.control.theta.trans ((le_max_left _ _).trans (le_max_right _ _))
  bound := by
    rw [←eq]
    have y : impulse P.N P.t₁ (P.r i j) ≤ F.K₂*pulseTheta P.N F.p F.Q*F.Q := F.law.total.2
    have k := (coefficients h.control).2.1
    rw [k] at y
    have c : a.K₂ ≤ ceiling a := (le_max_right _ _).trans (le_max_right _ _)
    exact y.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c
      (by unfold pulseTheta; positivity [P.hN,F.p_pos,F.hQ])) F.hQ.le)
  near := by
    intro t ht l
    rw [←h.control.lag] at l
    rw [←h.control.lower,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left F.p_pos.le) F.hc.le).trans
      (F.wide _ F.htau t ht l (F.minimum t ht))

def Main {i j : Fin n} (a : Constants T) (F : Profile P i j) (J : Set ℝ) :=
  ∀ t ∈ J, |t-F.tau| ≤ a.lag

def massI (e : LocalEdge P) := P.I_int e.left e.right (Icc 0 P.t₁)

theorem impulse_full (e : LocalEdge P) (eq : P.N = L) :
    impulse L P.t₁ (Repeat.radius e) = massI e := by
  rw [←eq]
  simp only [massI,GroupSystem.I_int,impulse,Repeat.radius,mul_inv,integral_const_mul]

end
end CoulombR12.TwoPrefixes
