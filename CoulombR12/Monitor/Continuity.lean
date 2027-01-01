import CoulombR12.Monitor.Tests

/-! Passing to the left limit for cycles and for the strict tree
in the coarse launch test. -/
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

variable {w : Targets}


theorem continuous_quant (G : Graph.Setup P) (F : FlowData a T) (u : Graph.Settings)
    (l : Sym2 (Fin n) → LocalEdge P) (j : Sym2 (Fin n)) (p : ℝ) :
    Continuous fun t => quant F u l t j p := by
  by_cases h : marked (background F) u.ψ (l j)
  · simp only [quant,h,ite_true]; exact continuous_const
  simp only [quant,h,ite_false]
  exact (G.omega (background F) u (l j)).cont p

theorem last_loop (G : Graph.Setup P) (o : Strong.IsOrbit F.extended y P.t₁ P)
    (hp : 0 < P.t₁) (old : ∀ t ∈ Ico 0 P.t₁, ¬ loops (· ≤ ·) F r₁ u l t) :
    ¬ loops (· < ·) F r₁ u l P.t₁ := by
  rintro ⟨i,hi,j,hj,v⟩
  let wt (t : ℝ) := Graph.sums (background F) u l (Marks.clip P.t₁ t)
  have cont (e) : Continuous fun t => wt t e :=
    Marks.extend hp.le (G.continuous_total o u (l e))
  have e : wt P.t₁ = Graph.sums (background F) u l P.t₁ := by
    unfold wt
    rw [Marks.clip_eq (right_mem_Icc.mpr hp.le)]
  unfold loopAt at v
  rw [← e] at v
  refine first_safe (continuous_quant G F u l) cont hp ?_ v
  intro t ht g
  unfold wt at g
  rw [Marks.clip_eq (show t ∈ Icc 0 P.t₁ from ⟨ht.1,ht.2.le⟩)] at g
  exact old t ht ⟨i,hi,j,hj,g⟩

theorem left_tree (G : Graph.Setup P) (hp : 0 < P.t₁)
    (h : tree (· < ·) F u l i P.t₁) :
    P.t₁ ∈ closure (Ico 0 P.t₁ ∩ {t | tree (· ≤ ·) F u l i t}) := by
  obtain ⟨H,c,d,k,a,j,v,z,r⟩ := h
  have left (e : Sym2 (Fin n)) (x : ℝ)
      (h : x < Graph.realMass (background F) u (l e) P.t₁) :
      ∀ᶠ t in 𝓝[<] P.t₁, x ≤ Graph.realMass (background F) u (l e) t := by
    have p := (wt_cont G.h0 (background F).hT u.tp u.ap G.n₃ (l e)).1
    exact ((p.continuousAt.eventually (lt_mem_nhds h)).filter_mono
      nhdsWithin_le_nhds).mono fun _ m => le_of_lt m
  have m : ∀ᶠ t in 𝓝[<] P.t₁, ∀ e ∈ H.edgeSet, e ≠ j →
      marked (background F) u.ψ (l e) ∨ P.N^(-2*α₀) ≤ Graph.realMass (background F) u (l e) t := by
    apply (Filter.eventually_all_finite H.edgeSet.toFinite).mpr
    intro e he
    by_cases b : e = j
    · exact Eventually.of_forall fun _ y => False.elim (y b)
    rcases r e he b with q|q
    · exact Eventually.of_forall fun _ _ => Or.inl q
    exact (left e _ q).mono fun _ y _ => .inr y
  apply mem_closure_of_tendsto (f:=id) (show Tendsto id (𝓝[<] P.t₁) (𝓝 P.t₁) from tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ico_mem_nhdsLT hp,left j _ z,m] with t q b f
  exact ⟨q,H,c,d,k,a,j,v,b,f⟩

end
end CoulombR12.Monitor
