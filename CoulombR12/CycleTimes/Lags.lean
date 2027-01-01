import CoulombR12.CycleTimes.Clip

/-! The physical product inequality with arbitrary tie breaking, without connectivity or positivity of the successive gaps. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
open scoped Interval RealInnerProductSpace
open Passages Marks Graph Angles Individual Dates Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open Moments (clock spread spread_pos quart)
variable {n g k R : ℕ} {N D Z d a t b c α β ψ ε ν L K M γ C δ : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {G : SimpleGraph (Fin n)} {i : Sym2 (Fin n)}

attribute [local irreducible] Sync.size
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Reduction.Blocks

/-- Equation eq:lagcap on an arbitrary graph of bounded cycle rank.
The ordering and choice of shortest gaps can break ties arbitrarily. -/
def Lags (B : VlasovBackground) (u : Settings) (R k : ℕ)
    (f : Sym2 (Fin n) → LocalEdge P) :=
  let W := sums B u f P.t₁
  let Z := P.N^u.ζ
  ∀ (G : SimpleGraph (Fin n)), graphNullity G ≤ R →
    let U := cyclic (above G W Z)
    (∀ i ∈ U, ¬marked B u.ψ (f i) ∧ W i = Dates.mass B u (f i) ∧ Isolated B (f i) u.ε) ∧
    U.card ≤ R*k ∧
    ∀ {m : ℕ} (s : Sym2 (Fin n) → ℝ) (E : Fin m → Sym2 (Fin n)), Sorted G s E →
      ∀ J, Shortest (gap (s ∘ E)) R J →
      (∏ j ∈ J, min 1 (Z * gap (s ∘ E) j)) ≤ capFactor Z W (⊤ : G.Subgraph) *
        ∏ e ∈ U, factor B u f U e (s e)

theorem Choice.gaps (h : Span cal u p M P) (x : Choice B u p a b δ k f) (R : ℕ)
    (hm : 1 ≤ M)
    (one : 2*spread cal u*Real.log P.N^2 * P.N^(-(2*a)) ≤ 1/4)
    (two : (2*M*(2*spread cal u*Real.log P.N^2)+1)*P.N^(-(2*a)) < 1/2) :
    Lags B u R k f := by
  have hn : 1 ≤ P.N := by linarith [h.setup.n₃]
  unfold Lags
  intro W Z G rank U
  have e : Lag.Estimate G W R k Z (Lag.multiplier B u f) :=
    Lag.integrated rank (Real.rpow_pos_of_pos P.hN _)
      (Real.rpow_le_rpow_of_exponent_le hn x.bp.le)
      (by positivity [spread_pos cal u]) (zero_le_one.trans hm) one two
      (fun i => (h.setup.total_pos B u (f i) ⟨h.setup.h0 ▸ P.ht,le_rfl⟩).le)
      (fun i => mono h.setup B u (f i)) (x.small h) (x.single G) (x.caps h G)
  refine ⟨fun _ hi => x.cyclic_edge h hi,e.count,?_⟩
  intro m s E sort J shortest
  refine (e.lag s E sort J shortest).trans_eq (congrArg (capFactor Z W (⊤ : G.Subgraph) * ·) ?_)
  exact Finset.prod_congr rfl fun i hi => x.multiplier_eq h hi (s i)

end
end CoulombR12.CycleTimes
