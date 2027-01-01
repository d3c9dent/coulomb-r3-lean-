import CoulombR12.Lag.Heavy

/-! Realization of the clipped lag inequality on the actual quantile table at the first stop. -/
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

theorem centre_control (he : e ∈ cyclic (above G (sums B A f P.t₁) (P.N^A.ζ)))
    (a : high P A (f e)) :
    Sync.Central (clock B A ∘ f) (Angles.duration ∘ f) (centre ∘ f)
      (2*spread D A*Real.log P.N^2) M e := by
  have h := x.off he
  have p : P.N^A.ζ < Graph.total B A (f e) P.t₁ := (cyclic_info he).2
  have i := (x.heavy h p).2
  have mass : P.N^(-(1/10:ℝ)) ≤ Graph.total B A (f e) P.t₁ :=
    (Real.rpow_le_rpow_of_exponent_le x.lane.data.jump.one (by linarith [x.scale.1])).trans p.le
  have r := x.lane.data.setup
  have mono := (r.omega B A (f e)).mono P.t₁
  have q : edgeQ (f e) B.T A.Tbar A.A P.t₁ (1/2) ∈ Outer.decile B A (f e) :=
    ⟨mono (by norm_num),mono (by norm_num)⟩
  simp only [Sync.Central,Function.comp_apply,Moments.clock,h,↓reduceIte]
  exact ⟨div_pos ((Marks.trace r.h0 (f e)).pos _ (Marks.trace r.h0 (f e)).first_mem)
    (r.pos (f e)),Moments.quart_width x.lane i,Outer.span_band x.lane h i a mass q⟩

theorem physical (rank : graphNullity G ≤ w.R) :
    Estimate G (sums B A f P.t₁) w.R (length w) (P.N^A.ζ) (multiplier B A f) := by
  have b := x.bounds
  have h := x.lane.data
  refine integrated (h:=Angles.duration ∘ f) (τ:=centre ∘ f) rank
    (Real.rpow_pos_of_pos P.hN _) (Real.rpow_le_rpow_of_exponent_le h.jump.one x.scale.2.1.le)
    (by positivity [Moments.spread_pos D A]) (zero_le_one.trans b.m) b.one b.two
    (fun e => (h.setup.total_pos B A (f e) ⟨h.date.le,le_rfl⟩).le)
    (fun e => Moments.clock_mono x.lane (f e)) x.tree (x.no_single G) ?_
  intro e he t a
  obtain ⟨q,v⟩ := costly (B:=B) (A:=A) (u:=f e) (C:=t) a
  exact ⟨x.centre_control he q,v⟩

theorem lag (rank : graphNullity G ≤ w.R) :
    Estimate G (sums B A f P.t₁) w.R (length w) ((n:ℝ)^A.ζ) (multiplier B A f) := by
  rw [← x.lane.data.size]
  exact x.physical rank

end Source

end
end CoulombR12.Lag
