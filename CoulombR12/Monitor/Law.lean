import CoulombR12.Monitor.Tests

/-! The R12 time law on the restricted system. In particular the
uniform component is still on the entire interval. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}

variable {w : Targets} {V : VlasovBackground}

namespace Setup
variable (H : Setup P) (m : s ∈ Icc 0 P.t₁)


lemma orbit (o : Strong.IsOrbit B y v P) :
    Strong.IsOrbit B y s (H.slice m) :=
  ⟨m.1,m.2.trans (o.finish.le.trans o.2.1),rfl,rfl,o.2.2.2.2⟩

lemma cdf_slice (e : LocalEdge P) (d : t ≤ s) :
    Sync.cdf ((H.part m e).omega T Tbar A) t = Sync.cdf (e.omega T Tbar A) t := by
  rw [Sync.cdf,H.part_mass m,Wt,PrefixMass.mass,inter_eq_self_of_subset_right (Iic_subset_Iic.mpr d)]
  rfl

lemma q_slice (d : t ≤ s) (e : LocalEdge P) (u : Graph.Settings) (V : VlasovBackground) :
    edgeQ (H.part m e) V.T u.Tbar u.A t = edgeQ e V.T u.Tbar u.A t := by
  funext p
  have x := H.toSetup.omega V u e
  have y := (H.sliced m).toSetup.omega V u (H.part m e)
  obtain ⟨ha,ea⟩ := x.spec t p
  obtain ⟨hb,eb⟩ := y.spec t p
  have z : edgeQ (H.part m e) V.T u.Tbar u.A t p ∈ Icc
      (-P.pulseInitialWindow e.left e.right u.Tbar) P.t₁ := ⟨hb.1,hb.2.trans m.2⟩
  apply x.strict.injOn z ha
  exact (H.cdf_slice m e hb.2).symm.trans
    (eb.trans ((congrArg (_ * ·) (H.cdf_slice m e d)).trans ea.symm))

lemma quant_slice (d : t ≤ s) (F : FlowData a T) (u : Graph.Settings)
    (l : Sym2 (Fin n) → LocalEdge P) :
    quant F u (H.part m ∘ l) t = quant F u l t := by
  funext j p
  unfold quant
  simp only [comp_apply]
  have eq : edgeQ (H.part m (l j)) T u.Tbar u.A t = edgeQ (l j) T u.Tbar u.A t :=
    H.q_slice m d _ u (background F)
  rw [eq]
  rfl

lemma wt_slice (e : LocalEdge P) (d : t ≤ s) :
    wt (H.part m e) T Tbar A t = wt e T Tbar A t := H.cdf_slice m e d

lemma total_slice (u : Graph.Settings) (V : VlasovBackground) (e : LocalEdge P) (d : t ≤ s) :
    Graph.total V u (H.part m e) t = Graph.total V u e t := by
  unfold Graph.total Graph.raised Graph.realMass
  rw [H.wt_slice m e d]
  rfl

lemma law_slice (u : Graph.Settings) (V : VlasovBackground) (e : LocalEdge P) (d : t ≤ s) :
    Graph.law V u (H.part m e) t = Graph.law V u e t := by
  unfold Graph.law Graph.ratio Graph.raised Graph.realMass
  rw [H.wt_slice m e d,H.part_weight m,Measure.restrict_restrict measurableSet_Iic,
    inter_eq_self_of_subset_left (Iic_subset_Iic.mpr d)]
  rfl

lemma sums_slice (u : Graph.Settings) (V : VlasovBackground)
    (l : Sym2 (Fin n) → LocalEdge P) (d : t ≤ s) :
    Graph.sums V u (H.part m ∘ l) t = Graph.sums V u l t :=
  funext fun j => H.total_slice m u V (l j) d

lemma price_slice (u : Graph.Settings) (V : VlasovBackground) (D Z : ℝ) (hn : 3 ≤ n)
    (l : Sym2 (Fin n) → LocalEdge P) (d : t ≤ s) :
    Graph.price V u D Z hn (H.part m ∘ l) t = Graph.price V u D Z hn l t := by
  have w : Graph.stamps V u hn (H.part m ∘ l) t = Graph.stamps V u hn l t := by
    funext j i
    unfold Graph.stamps
    rw [comp_apply,H.law_slice m u V _ d]
  unfold Graph.price
  rw [w,H.sums_slice m u V l d]

lemma cross_slice (d : t ≤ s) :
    Graph.cross r₁ V u D Z hn (H.part m ∘ l) t ↔ Graph.cross r₁ V u D Z hn l t := by
  unfold Graph.cross Graph.rank
  rw [H.price_slice m u V D Z hn l d]
  rfl

end Setup
end
end CoulombR12.Monitor
