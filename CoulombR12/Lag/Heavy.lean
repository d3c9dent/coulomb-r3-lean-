import CoulombR12.Lag.Indices

/-! A heavy cyclic edge is unmarked, has its true physical mass and is isolated in the active history. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Lag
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
open Reduction.Blocks Exterior
open Passages.Individual
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n} {L ζ : ℝ}
attribute [local irreducible] Sync.size
open Moments (Lane spread clock)
variable {G : SimpleGraph (Fin n)}

namespace Source
variable (x : Source D w A Λ d M f)
include x

theorem scale : 0 < A.ζ ∧ hi w < A.ζ ∧ 2*w.p.lam ≤ A.ζ := by
  rw [x.bounds.z]
  exact ⟨by linarith [w.hz,w.p.hlam_pos],(apart w).2.2,by linarith [w.hz,w.p.hlam_pos]⟩

theorem tree (S) (h : loopSet (above G (sums B A f P.t₁) (P.N^A.ζ)) S) :
    S.card ≤ length w := by
  obtain ⟨u,v⟩ := loop_above h
  have hn : 1 < P.N := by linarith [x.lane.data.setup.n₃]
  have g := large w
  rw [← x.bounds.z] at g
  exact (loop_small hn x.scale.1 (by linarith [w.hd,w.hd']) g _ x.trees S (loop_mono le_top u) v).le

theorem no_single (G : SimpleGraph (Fin n)) :
    ¬Sync.Single G (clock B A ∘ f) (sums B A f P.t₁) (length w) (P.N^(hi w)) (P.N^(-(2*lo w))) := by
  rintro ⟨S,u,v,y,h,t⟩
  exact x.safe 0 (Nat.zero_le _) 0 w.active ⟨S,loop_mono le_top u,h,t,.inl ⟨v,y⟩⟩

theorem off (he : e ∈ cyclic (above G (sums B A f P.t₁) (P.N^A.ζ))) :
    ¬Marks.marked B A.ψ (f e) := by
  obtain ⟨S,loop,m⟩ := cyclic_iff.mp he
  have ne : S.Nonempty := ⟨e,m⟩
  have mon : ∀ i, Monotone ((clock B A ∘ f) i) := fun i => Moments.clock_mono x.lane (f i)
  have hn := x.lane.data.jump.one
  have hb := Real.rpow_le_rpow_of_exponent_le hn x.scale.2.1.le
  have t := span hb mon (x.tree (G:=G)) (x.no_single G) (Real.rpow_pos_of_pos P.hN _) le_rfl loop ne
  apply Moments.no_flag x.bounds.time
  refine (span_controls mon ne m).1.trans (t.trans ?_)
  exact (div_le_self (by positivity) (Real.one_le_rpow hn x.scale.1.le)).trans
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith [(apart w).1]))

theorem heavy (z : ¬Marks.marked B A.ψ u) (h : P.N^A.ζ < Graph.total B A u P.t₁) :
    Graph.total B A u P.t₁ = Dates.mass B A u ∧ Isolated B u A.ε := by
  have hn := x.lane.data.jump.one
  have a := Moments.exact_mass x.lane z x.bounds.toll
    ((Real.rpow_le_rpow_of_exponent_le hn (by linarith [x.scale.1] : -(0:ℝ) ≤ A.ζ)).trans_lt h)
  refine ⟨a,x.lane.data.actual.large u ?_⟩
  exact ((Real.rpow_le_rpow_of_exponent_le hn x.scale.2.2).trans h.le).trans_eq a

end Source

end
end CoulombR12.Lag
