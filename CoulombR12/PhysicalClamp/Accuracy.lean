import CoulombR12.PhysicalClamp.Allowance
import CoulombR12.CyclePowers.Height

/-! The all-velocity change of variables and the two signed comparisons at the printed P_c scale (cycle:acc). -/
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

/-- The derivative is controlled on *all* velocities. Only accuracy is conditional
on the observed edge. The canonical acceleration does not use the completing tree. -/
def Accurate (F : FlowData a T) (P : GroupSystem n) (e : LocalEdge P)
    (s ε : ℝ) (R : Scale) : Prop :=
  ∃ h : R.small ≤ 1/4,
    (∀ (H : ℝ) (d : 0 ≤ H) (y : R3) (σ : ℝ), σ ∈ Icc 0 H →
      (∀ u : R3, (∫ t in (0:ℝ)..H, ‖fderiv ℝ (R.B d y h σ t) u‖) ≤ ε) ∧
      ∀ l ≤ H, ∀ r ≤ H, ValidChange (R.effective d y h σ l r)) ∧
    ∃ U : Force T,
      (∀ t : ℝ, U.g t = R.B F.origin.2 (P.x e.left s-P.x e.right s) h s t
        (P.vRel e.left e.right s)) ∧
      U.cost ≤ 2*R.impulse ∧
      Follows F P e.left U (ε*fixedP P.N μ₁) ∧
      Follows F P e.right (orient true U) (ε*fixedP P.N μ₁)

theorem acc (F : FlowData a T) (cal : Calibration F.base) (A : Graph.Settings)
    (C₇ c C ε : ℝ) (one : 1 ≤ C₇) (cp : 0 < c) (cn : 0 ≤ C) (ep : 0 < ε)
    (ψ : A.ψ/1000 ≤ μ₀/2) :
    ∀ᶠ N : ℝ in atTop, ∀ {n : ℕ} {P : GroupSystem n} {e : LocalEdge P}
      {f : Profile P e.left e.right} {s : ℝ}, P.N = N → Match cal f →
      Actual F.base P → s ∈ Icc 0 P.t₁ → P.r e.left e.right s ≤ C₇*f.p →
      N^μ₀ ≤ Dates.mass F.base A e → N^(-32*μ₁) ≤ 2*f.Q → angle e ≤ N^(-2*ι₀) →
      Marks.Off e F.base.T A.Tbar A.A A.ψ (cell F.base.T F.base.L0) →
      signal F.base e P.t₁ ≤ C*Marks.raw N (2*μ₁) →
      ∀ R : Scale, R.n = N → R.c = c → Bin f C₇ R.c R.p R.q → Accurate F P e s ε R := by
  obtain ⟨δ,dp,z⟩ := allowance cal C₇ c ε one cp ep
  have kp := (cell_spec F.base.hT F.base.hL0).1
  filter_upwards [z,CyclePowers.height cal A,CyclePowers.external C δ cn dp,
    CyclePowers.available_width (min 1 (cell F.base.T F.base.L0/2)) (by positivity),
    Scale.derivative_small c 8 (2*ι₀) ε cp (by positivity [CyclePowers.angles]) ep,
    eventually_ge_atTop (1:ℝ)]
    with N k H l w d n₁ n P e f s sz m ph ht central heavy floor ang un sig R rn rc v
  subst N
  subst c
  have g := H rfl m heavy floor
  have sec := CyclePowers.secondary_bound m A n₁ ψ un g
  have hi := (Real.one_le_rpow n₁ (show 0 ≤ μ₀/2 by
    positivity [CyclePowers.exponent_ratio.1])).trans g
  have wt : width P.N f.Q ≤ min 1 (f.lag/2) := by rw [m.cell];exact w f.Q floor
  obtain ⟨sm,room⟩ := k _ _ floor l
  have ext : 0 ≤ C*Marks.raw P.N (2*μ₁) := by unfold Marks.raw;positivity [P.hN]
  have a₀ := data m ph ht central hi wt ext sig sm
  obtain ⟨h,global⟩ := d R rn rfl (small R rn v (CyclePowers.angle_of m ang))
  obtain ⟨U,eq,cost,x,y⟩ := phase a₀ R h rn v sec
  exact ⟨h,global,U,eq,cost,x.mono room,y.mono room⟩

end
end CoulombR12.PhysicalClamp
