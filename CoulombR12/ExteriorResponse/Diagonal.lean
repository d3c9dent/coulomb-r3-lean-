import CoulombR12.ExteriorResponse.Joint
import CoulombR12.ExteriorResponse.Outside

/-! Path and two-particle estimates including existence, the determinant and both time directions for bounded measurable fields. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorResponse
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m : ℕ}
open Moments (clock spread spread_pos)
variable {C₁ : ℝ} 
open WordBounds

open Diagonal Centres
variable {ν W L : ℝ}

theorem diagonal_at (p : Scales.Tiny w ε) (k : Secant B w L)
    (tiny : w.p.nu < A.ψ/10^8) (low : inflation B A.ψ ≤ 1)
    (wc : 1 ≤ C) (g : Allow D w A ε n)
    (b : Bags w A.ζ ε D₀ Z n) (bd : Insertion.Boundary w A D₀ Z ε n)
    (rt : Centres.Rates w D D₀ ε L (C*B.T) A.A n)
    (s : Compared T D w A H Λ C₁ ε D₀ Z)
    (dx : Dates.Ready D A w.p Λ d M P) (dy : Dates.Ready D A w.p Λ d M Q)
    (vp : 0 ≤ ν) (hv : ν ≤ w.p.nu) :
    Diagonal.Propagation H (duration P Q) (C*B.T) n ε (loss B ν) T.kE (joint T B A ν) := by
  let R := Centres.rules w H (flags B A.ψ (l T)) D₀
  have x := s.left.side p tiny bd dx
  have y := s.right.side p tiny bd dy
  have eq := flags_eq s x y
  have pay := charges (T:=T) (R:=R) x y g k vp
  have u := b _ _ (sum_pos dx (l T)) (stamp_nn _ _ _ _) (stamp_sum dx T.size (l T)) s.left.chosen
  have v := b (U:=flags B A.ψ (rgt T)) _ _ (sum_pos dy (rgt T)) (stamp_nn _ _ _ _)
    (stamp_sum dy T.size (rgt T)) s.right.chosen
  rw [←eq] at v
  have bag (J : Family (Fin n)) {i j : Fin n} {a : (⊤ : SimpleGraph (Fin n)).Walk i j}
      (h : Along R J a) : BagBound R J w.R n D₀ ε w.α (Centres.joined T B A) :=
    join_bags (fun e => (sum_pos dx (l T) e).le) (fun e => (sum_pos dy (rgt T) e).le)
      (u.2 J h) (v.2 J h)
  have n₂ : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by have := T.size; omega)
  have bound : Diagonal.Uniform R (duration P Q) (C*B.T) n ε (loss B ν) T.kE (joint T B A ν) :=
    Propagation.multicentre (r:=R) (w:=Centres.joined T B A) u.1
      (fun _ => Real.sqrt_nonneg _) bag rt.fact (zero_le_one.trans (uniformC_one D))
      (zero_lt_one.trans_le k.one) A.ap (mass_pos D).le n₂ p.1 (ep p) w.ha
      rt.big (by unfold loss; positivity) (loss_le tiny low hv)
      rt.count (Centres.measurable T) pay T.limited
  have t := (min_le_left P.t₁ Q.t₁).trans dx.stop
  exact Diagonal.propagation (r:=R) (@bound) T.limited T.l.positive.le
    (t.trans (le_mul_of_one_le_left B.hT.le wc))

/-- Proposition p:diag. The path coefficient C is fixed before the bound on A.A.
The joint exponent 6ε+3 loss equals 6ε+8(J₀+1)ν by loss_eq. -/
theorem proposition_diag (supply : D.Supply.{0} w.β) (p : Scales.Tiny w ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → ∀ C : ℝ, 1 ≤ C →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ A : Settings, Regime w D A → A.A ≤ a₀ →
    ∀ Λ : Finset ℝ, (∀ ν ∈ Λ, 0 < ν) → w.p.nu ∈ Λ → ∀ C₁ : ℝ, 0 < C₁ →
    ∀ᶠ n : ℕ in atTop, ∀ {P Q : GroupSystem n} {T : Twin P Q} {H : Full n},
    Compared T D w A H Λ C₁ ε D₀ Z → ∀ ν, 0 ≤ ν → ν ≤ w.p.nu →
    Diagonal.Propagation H (duration P Q) (C*B.T) n ε (loss B ν) T.kE (joint T B A ν) := by
  obtain ⟨L,k⟩ := Centres.secant B w
  filter_upwards [bags p (ExteriorBounds.tiny p).2,Insertion.all_settings w p.1] with Z hb bd D₀ dp C wc
  obtain ⟨a₀,m,j⟩ := Centres.factor p D k dp (show 0 < C*B.T by positivity [B.hT])
  refine ⟨a₀,m,?_⟩
  intro A h ua Λ pp mem C₁ cp
  obtain ⟨M,prep⟩ := (WordBounds.ready B A w supply h.tol h.shrink h.narrow h.gamma cp pp mem
    (half_pos w.p.hnu_pos) (half_lt_self w.p.hnu_pos)).exists
  filter_upwards [hb D₀ dp,j _ A.ap ua,eventually_allow D p h.shrink,prep,bd D₀ dp]
    with n b rt g read bound P Q T H s ν vp hv
  rw [←h.inheritZ] at b
  exact diagonal_at p k h.fine h.inflation wc g b (bound A (h.spread p)) rt s
    (read s.left.prior) (read s.right.prior) vp hv

end
end CoulombR12.ExteriorResponse
