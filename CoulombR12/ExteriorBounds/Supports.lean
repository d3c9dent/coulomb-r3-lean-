import CoulombR12.ExteriorBounds.Integral
import CoulombR12.ExteriorBounds.Summable

/-! Sum every admissible support and absorb the masked expansion into the actual exterior equation. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

namespace Input
variable (x : Input T D w A H Λ d M ε C)
include x

theorem words (D₀ : ℝ) (du : D₀ ≤ 1) (con : I.Connected) (ne : I.edgeSet.Nonempty)
    (sz : I.edgeSet.ncard ≤ ⌈D₀*Real.log n⌉₊)
    (rank : graphNullity I.spanningCoe ≤ w.R) (m₁ : ℕ) :
    wordSum (rules T w B A H D₀) (restrict H T.kE) (duration P Q) I m₁ ≤
      ENNReal.ofReal (wordPrice T D w A C I (repeatsMax w) m₁) := by
  by_cases ext : ∀ e ∈ I.edgeSet, outer H e
  swap
  · push Not at ext
    obtain ⟨e,h,f⟩ := ext
    rw [absent h f]
    exact bot_le
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast T.size
  have sn : ⌈D₀*Real.log n⌉₊ ≤ blockCount (n:ℝ) :=
    Nat.ceil_mono (mul_le_of_le_one_left (log_pos_of_three_le h3).le du)
  have card : (Set.toFinite I.edgeSet).toFinset.card = I.edgeSet.ncard :=
    (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  have pos : (Set.toFinite I.edgeSet).toFinset.Nonempty := by
    obtain ⟨e,h⟩ := ne
    exact ⟨e,by simpa using h⟩
  exact x.integral ext con pos rank (by omega) _ _

theorem exterior (p : Scales.Tiny w ε) (t : SummableAt w D C ε A.ζ D₀ Z A.A n)
    (left : Extraction.selected w B A ε D₀ Z P.t₁ T.size (l T) H)
    (right : Extraction.selected w B A ε D₀ Z Q.t₁ T.size (rgt T) H) :
    Outside (rules T w B A H D₀) T.kE (duration P Q) n w.α w.σ := by
  let r := rules T w B A H D₀
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast T.size
  have h2 : 2 ≤ (n:ℝ) := by linarith
  have bl : 0 < blockCount (n:ℝ) := one_le_blockCount h3
  have su := (min_le_left P.t₁ Q.t₁).trans (x.pair.left.data.stop.trans B.hT_le_one)
  have mk := Centres.measurable T
  refine solve T.ha su T.limited mk (by linarith) t.absorb ?_
  have ln := log_pos_of_three_le h3
  have sp := w.lower
  have nm : 0 < r.n := Nat.ceil_pos.mpr (mul_pos t.dp ln)
  have mp : 0 < r.M := Nat.ceil_pos.mpr (by positivity : 0 < 40/w.σ)
  have mm : 40 ≤ (r.M:ℝ)*w.σ := (div_le_iff₀ sp).mp (Nat.le_ceil _)
  have v := x.pair.left.data
  have u := x.pair.right.data
  have nn := Centres.stamp_nn B A T.size (l T)
  have qq := Centres.stamp_nn B A T.size (rgt T)
  have one := t.prep bl (flags B A.ψ (l T)) H _ (Centres.sum_pos v (l T)) _ nn
    (Centres.stamp_sum v T.size (l T)) left r.reg r.M
  have two := t.prep bl (flags B A.ψ (rgt T)) H _ (Centres.sum_pos u (rgt T)) _ qq
    (Centres.stamp_sum u T.size (rgt T)) right r.reg r.M
  rw [← x.pair.flags] at two
  have reg : ∀ i j, i ∈ H.verts → j ∉ H.verts → s(i,j) ∈ r.reg := by
    intro i j ij out
    have ne : i ≠ j := fun e => out (e ▸ ij)
    apply x.pair.regular_touch
    exact ⟨fun z => out (Subgraph.mem_verts_of_mem_edge z (Sym2.mem_mk_right ..)),
      i,j,rfl,ij,by simpa using ne⟩
  have h : Ready r w.R := ready w.hk w.hd (w.hd'.trans w.hu) rfl rfl one.1 one.2.1 nm mp reg
  have pp : 0 ≤ startCost B.T A.A C n w.R (Lag.length w) := by unfold startCost; positivity
  have cp : 0 ≤ base D C := by unfold base; positivity [x.pair.secant.one]
  intro Y hy
  exact stopped_costs h p.1 w.ha sp (tiny p).1 mm h2 pp cp A.ap.le B.hT.le t.poly
    (restrict H T.kE) _ su (meas H mk)
    (score w B A T.size (l T) r.M) (score w B A T.size (rgt T) r.M)
    (fun I => supportF_nonneg bl I (capFactor_pos _ _ _).le _ nn _)
    (fun I => supportF_nonneg bl I (capFactor_pos _ _ _).le _ qq _)
    (fun _ con ne sz rank m => x.words D₀ t.du con ne sz rank m)
    (fun ret i j hi hj => ⟨one.2.2.2 ret i j hi hj,two.2.2.2 ret i j hi hj⟩) t.fac Y hy

end Input

end
end CoulombR12.ExteriorBounds
