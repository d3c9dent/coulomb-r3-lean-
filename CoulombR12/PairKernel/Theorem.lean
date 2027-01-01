import CoulombR12.PairKernel.Crown

/-! All three pair-kernel conclusions from the original graph stop. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords
open TwoChords.Residence (Test Shell equivalent base thin thick reserve shellC)
open TreeVolume (actual)
open CoulombR3.Section4.Marginal (Free)
open Restoration (R Rp)
open VelocityTest (name)
open Residence (same_at)
open Fan (absorb)
variable {n : ℕ} {a M D Z σ η χ μ β s t p q K E Y₀ C H N δ u r V W : ℝ}
    {P : GroupSystem n} {i j l : Fin n} {e f g : LocalEdge P}
    {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {cal : Calibration F.base} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n} {w₀ : Monitor.Targets}
    {X Y : ℝ → PhasePoint} {S : Set (Fin n)} {o : Option (LocalEdge P)}
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Section2.Sync
variable {B : VlasovBackground}
variable {U : Calibration B}
variable (ok : Room w U A K μ P.N) (h : Facts B w A U P)
open VelocityTest Reduction
variable {k : ℕ} {G : Full n}

structure Conclusion (a : ℝ) (B : VlasovBackground) (A : Graph.Settings)
    (P : GroupSystem n) (E μ C : ℝ) (S : Set (Fin n)) (o : Option (LocalEdge P)) : Prop where
  all : ∀ {i j} {X Y : ℝ → PhasePoint}, i ∈ S → j ∈ S → i ≠ j →
    Admit a P E μ i X → Admit a P E μ j Y →
    Speed a P X Y C ∧ Tight a P μ X Y (C*P.N^(1/3:ℝ))
  direct : ∀ {i j} {X Y : ℝ → PhasePoint} {e : LocalEdge P} {p q : ℝ},
    i ∈ S → j ∈ S → name e = s(i,j) → Ordinary B A o e →
    Dyadic e p q → Admit a P E μ i X → Admit a P E μ j Y →
    base μ P.N ≤ p*q ∧ Strong a P μ X Y C q
  fixed : ∀ {i j : Fin n} {X Y : ℝ → PhasePoint} {g : LocalEdge P} {Q : ℝ},
    o = some g → name g = s(i,j) → g.initialScale ≤ Q → Q ≤ 2*g.initialScale →
    Admit a P E μ i X → Admit a P E μ j Y → Strong a P μ X Y C Q
  crown : ∀ {i j z} {e f g : LocalEdge P} {p q u v Q : ℝ}, i ∈ S → j ∈ S → z ∈ S →
    name e = s(i,j) → some e ≠ o → Dyadic e p q →
    name f = s(j,z) → some f ≠ o → Dyadic f u v →
    o = some g → name g = s(i,z) → Q ≤ 2*g.initialScale →
    Paid μ P.N C Q p q ∨ Paid μ P.N C Q u v
  adjacent : ∀ {i j z} {e f : LocalEdge P} {p q u v : ℝ}, i ∈ S → j ∈ S → z ∈ S →
    name e = s(i,j) → Dyadic e p q → name f = s(i,z) → Dyadic f u v → j ≠ z →
    some e ≠ o → some f ≠ o → (∀ g, o = some g → i ≠ g.left ∧ i ≠ g.right) →
    base μ P.N ≤ p*q ∨ base μ P.N ≤ u*v

theorem assemble (y : Site w cal A (size F.base w) μ S o)
    (c : Rates w cal (size F.base w) E C) : Conclusion a F.base A P E μ C S o := by
  constructor
  · intro i j X Y a _ ij x u
    exact coarse y.facts x u c y.room ij (y.phase a ij)
  · intro i j X Y e p q a b m d z x u
    have f := Residence.touch m a b
    have ap := y.isolate f d.1 (fun g e' ad => .inl (d.2 g e' ad))
    obtain ⟨al,pay⟩ := aligned y.room y.facts (y.edge e (.inl f.1) d.1) ap (mark y.facts z)
    exact ⟨pay,precise y.facts x u c y.room m ap al (y.phase a (Residence.distinct m))⟩
  · intro i j X Y g Q apex m a b x u
    obtain ⟨_,app,v⟩ := y.apex g apex
    exact precise y.facts x u c y.room m app
      (at_apex y.room.first ((y.facts.pq g).trans_le a) a b)
      (Residence.to_pair m (heavy_phase y.room y.facts app v))
  · exact fun {_ _ _ _ _ _ _ _ _ _ _} => y.around c
  exact fun {_ _ _ _ _ _ _ _ _} => y.shared c

/-- R12 l:pairkernel. The common constant is fixed before n, the whole stopped
history, the test graph, either regime, its dates, dyadic scales, radii and paths.
No restriction on the field integral on the full classical interval is used. -/
theorem lemma_pairkernel (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (supply : cal.Supply.{0} w.β)
    (ep : 1 ≤ E) :
    ∃ C, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
        {D Z : ℝ} {Λ : Finset ℝ} {w₀ : Monitor.Targets},
      Monitor.Stopped F w A D Z Λ w₀ hn hc x →
      Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
      w.δ' ≤ w.p.deltaStar → Graph.Terminal w D Z n →
      ∀ {G : Full n} {β η μ : ℝ} {k : ℕ} {o : Option (LocalEdge P)},
      Admission.terminal w F.base A β η k (labels hn hc) G → η ≤ μ →
      (μ = μ₀ ∨ μ = μ₁) → Regime F.base A μ G hn hc o →
      Conclusion a F.base A P E μ C G.verts o := by
  obtain ⟨C,c⟩ := rates w cal (size F.base w) ep
  refine ⟨C,c.one,?_⟩
  have mp : 0 < μ₀ := by norm_num [μ₀,Tree.d₀,Fan.η]
  have sp : 0 < μ₁ := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η]
  have le : μ₁ ≤ μ₀ := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η]
  filter_upwards [isolates F w A cal,Comparison.controls F w A supply,
    room w cal A mp le_rfl (large F.base w),room w cal A sp le (large F.base w)]
    with n iso facts l r
  intro P hn hc x D Z Λ w₀ tr start delta term G β η μ k o gr em m rg
  have f := basic tr (facts tr start delta term) supply
  have a : Room w cal A (size F.base w) μ P.N := by
    rw [tr.setup.size];rcases m with rfl|rfl <;> assumption
  exact assemble (site tr f (iso tr start delta term) a gr em rg) c

end
end CoulombR12.PairKernel
