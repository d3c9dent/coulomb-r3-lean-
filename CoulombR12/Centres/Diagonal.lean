import CoulombR12.Centres.Bags
import CoulombR12.Centres.Factor

/-! R12 diagonal propagation on every selected path and joint block. No propagation bound is assumed. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {u : LocalEdge P} {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior Diagonal
variable {R : Rules (Fin n)} {J : Family (Fin n)} {i j₀ : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk i j₀}
variable {ζ W L : ℝ} {U : Finset (Sym2 (Fin n))}

theorem diagonal_at (p : Scales.Tiny w ε) (k : Secant F.base w L)
    (tiny : w.p.nu < A.ψ/10^8) (low : inflation F.base A.ψ ≤ 1)
    (wc : 0 ≤ C) (g : Allow cal w A ε n)
    (b : Bags w A.ζ ε D₀ Z n) (bd : Insertion.Boundary w A D₀ Z ε n)
    (look : Groups F w cal A Λ D₀ Z n)
    (rt : Rates w cal D₀ ε L ((C+2)*F.base.T) A.A n) :
    Response.DiagonalEstimate F w cal A Λ β d M ε D₀ Z C n := by
  intro P Q T H x y eq r _
  let R := rules w H (flags F.base A.ψ (l T)) D₀
  have x₁ := side p tiny bd look x
  have y₁ := side p tiny bd look y
  have pay := charges (T:=T) (R:=R) x₁ y₁ g k r
  have jq := both (T:=T) x y eq b
  have n₂ : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by have := T.size; omega)
  have bound : Diagonal.Uniform R (duration P Q) ((C+2)*F.base.T) n ε (Response.exponent F.base w r) T.kE (Response.eligible T F.base A w r) := Propagation.multicentre (r:=R) (w:=joined T F.base A) jq.1
    (fun _ => Real.sqrt_nonneg _) jq.2 rt.fact (zero_le_one.trans (uniformC_one cal))
    (zero_lt_one.trans_le k.one) A.ap (mass_pos cal).le n₂ p.1 (ep p) w.ha
    rt.big (Response.exponent_pos F.base w r).le (exponent_le tiny low r)
    rt.count (measurable T) pay T.limited
  have t := (min_le_left P.t₁ Q.t₁).trans x.data.stop
  exact Diagonal.propagation (r:=R) (@bound) T.limited T.l.positive.le
    (t.trans (le_mul_of_one_le_left F.base.hT.le (by linarith)))

theorem propagation (F : FlowData a σ) (p : Scales.Tiny w ε) (D : Calibration F.base)
    (delta : w.δ' ≤ w.p.deltaStar) (ζ : ℝ) (ez : 2*ε < ζ) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → ∀ C : ℝ, 0 ≤ C →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ A : Settings, A.ζ = ζ → A.A ≤ a₀ → A.Tbar ≤ 1 → A.ε = D.tol →
    A.ψ < 1/1000 → w.γ < A.ψ/2 → w.p.nu < A.ψ/10^8 → inflation F.base A.ψ ≤ 1 →
    ∀ Λ : Finset ℝ, ∀ᶠ n : ℕ in atTop, Graph.Terminal w D₀ Z n →
      Insertion.Boundary w A D₀ Z ε n → ∀ β d M : ℝ,
      Response.DiagonalEstimate F w D A Λ β d M ε D₀ Z C n := by
  obtain ⟨L,k⟩ := secant F.base w
  filter_upwards [bags p ez] with Z hb D₀ dp C wc
  obtain ⟨a₀,m,j⟩ := factor p D k dp (show 0 < (C+2)*F.base.T by positivity [F.base.hT])
  refine ⟨a₀,m,?_⟩
  intro A z ua bt tol t l f low Λ
  subst ζ
  filter_upwards [hb D₀ dp,j _ A.ap ua,eventually_allow D p (A:=A) ⟨f,by linarith⟩,
    eventually_groups F w D A Λ D₀ Z delta bt tol t l] with n b rt g v term bd β d M
  exact diagonal_at p k f low wc g b bd (v term) rt

end
end CoulombR12.Centres
