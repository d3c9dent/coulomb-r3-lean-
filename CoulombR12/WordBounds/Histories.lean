import CoulombR12.WordBounds.Witness
import CoulombR12.WordBounds.Integral

/-! The two-history hypotheses involve no interior selection, neither common interior phases nor common interior marks. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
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
variable {R : Rules (Fin n)} {m k : ℕ}
open Moments (clock spread spread_pos)
variable {C₁ x y : ℝ} {g : ℕ}

structure Histories (T : Twin P Q) (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (H : Full n) (Λ : Finset ℝ) (C₁ D₀ Z x y ε : ℝ) (g : ℕ) : Prop where
  left : Conditions D w A Λ C₁ D₀ Z x y g T.size (l T)
  right : Conditions D w A Λ C₁ D₀ Z x y g T.size (rgt T)
  single : Pruning.IsSingle B A P
  outside : ∀ i ∉ H.verts, Orbit.history P 0 i = Orbit.history Q 0 i
  crossing : Light B A H ε (l T)
  crossing' : Light B A H ε (rgt T)

theorem comparison (supply : D.Supply.{0} w.β) (sec : Centres.Secant B w C)
    (reg : Regime w D A) (tiny : Scales.Tiny w ε)
    (pp : ∀ ν ∈ Λ, 0 < ν) (mem : w.p.nu ∈ Λ) (cp : 0 < C₁)
    (xp : 0 < x) (xy : x < y) (yp : y < w.p.lam/10) (g : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → ∀ᶠ n : ℕ in atTop,
      ∀ {P Q : GroupSystem n} {T : Twin P Q} {H : Full n},
        Histories T D w A H Λ C₁ D₀ Z x y ε g →
          ∃ M : ℝ, Two T D w A H Λ (w.p.nu/2) M ε C (Sync.size g y) := by
  obtain ⟨M,u⟩ := (witness supply reg pp mem cp (half_pos w.p.hnu_pos)
    (half_lt_self w.p.hnu_pos) xp xy yp g).exists
  have gap : 2*ε < Graph.inflation B A.ψ := by
    have q := tiny.2.2.trans_le (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num))
    unfold Coordinates.Range.σ LocalTestParams.chi at q
    linarith [reg.fine,Pruning.factor_lower B A,A.pp]
  filter_upwards [Pruning.small_trees w (Sync.size g y)] with Z z D₀ pos
  filter_upwards [z _ pos,u,Centres.eventually_allow D tiny reg.shrink,
    eventually_thresh D w A,Centres.eventually_price D A] with n small pair al th price P Q T H s
  have a := pair small s.left
  have b := pair small s.right
  exact ⟨M,⟨⟨a.history.data,s.crossing,s.left.views,gap⟩,
    ⟨b.history.data,s.crossing',s.right.views,gap⟩,s.outside,price,sec,al,
    ExteriorBounds.matching a.history.data reg.tol th reg.narrow s.single⟩,a,b,
    (reg.spread tiny).le⟩

end
end CoulombR12.WordBounds
