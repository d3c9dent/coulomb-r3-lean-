import CoulombR12.FreeFactor.Theorem

/-! Supply the bulk, trace and phase controls from the original stopped history, uniformly before choosing a heavy edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.HeavySetup
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open TwoChords.Residence (base)
open Spread (PairBin)
set_option synthInstance.maxSize 900
open CoulombR3.Section4.Marginal (trial)
open TwoObserved (Peak)
set_option synthInstance.maxSize 1800
variable {n k : ℕ} {a σ H D d M Q Y m₀ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₁}
    {U : Full n} {r : Route w U} {g : Mount r} {c : Pick r}
    {e : LocalEdge h.P} {i j : Fin n}
    {p : Core r.q r.J → RoughPin} {x : PhasePoint}

structure Uniform (F : FlowData a σ) (w : Coordinates.Range)
    (A : Graph.Settings) (n : ℕ) : Prop where
  data : ∀ h : History F w A n μ₁, AnchorFlight.Data w F.extended A.A μ₁ h.P
  bound : ∀ h : History F w A n μ₁, Binned.Bound F w A h.P

theorem uniform (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (small : w.γ < μ₁) (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ n in atTop, Uniform F w A n := by
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof.{0} F.base w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A.A A.ap w.c w.hc
  filter_upwards [eventually_ge_atTop n₀,bulk_middle small cp,
    trace_middle (w.hβ.trans (w.hβγ.trans small)) (bulkTraceConst_pos F.base w.β)
      A.ap,Binned.bounded F w A delta] with n hn m q b
  refine ⟨?_,fun h => b h.tr h.start h.term⟩
  intro h
  refine ⟨VelocityPath.physical h.tr,?_,(w.hβγ.trans small).le,by exact_mod_cast h.hn⟩
  have t := (h.tr.endpoint h.delta h.term).2.2
  have sys : IsPhysicalSystem F.base (trial F.extended n) h.x.val h.P.t₁ h.P := h.tr.orbit
  obtain ⟨co,groups,rem,_⟩ := ok n hn _ _ _ _ sys h.start.state h.start.sep h.start.probe
    t.tree t.arms
  have u := isBulkAdmissible_bulkStrongNeighbors _ w.β w.hβ co
  refine ⟨?_,fun i => (u i).2.2,?_⟩
  · intro i t ht
    exact (rem i _ (u i) t ht.1 ht.2).trans (m t (ht.2.trans (sys.2.1.trans F.base.hT_le_one)))
  intro i j ne low t ht
  apply (localPair_trace_of_bulk sys h.hn A.ap groups ne ht).2.trans
  rw [h.count]
  exact q _ low

end
end CoulombR12.HeavySetup
