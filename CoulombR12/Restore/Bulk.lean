import CoulombR12.Restore.Joint

/-! Bulk remainder and trace estimates on the two original histories. The small derivative integral is absent. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate)
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ L : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
open Restoration (R Rp bulk_middle trace_middle row in_row self_out count_row)
open Passages Angles
variable {A η ε β : ℝ} {S : Finset (Fin n)} {H : Full n}

structure Actual (B : VlasovBackground) (P : GroupSystem n) : Prop where
  ph : Physical P
  stop : P.t₁ ≤ B.T
  sys : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (G : CharacteristicSample B n Ω)
    (o : Ω) (s : ℝ), IsPhysicalSystem B G o s P

def strong (w : Coordinates.Range) (B : VlasovBackground) (A : ℝ)
    (P : GroupSystem n) (i : Fin n) := bulkStrongNeighbors (bulkStrongGraph P B.T A w.β) i
structure Ready (w : Coordinates.Range) (B : VlasovBackground) (A η : ℝ)
    (P : GroupSystem n) : Prop where
  rem : ∀ i, ∀ t ∈ Icc 0 P.t₁, ‖bulkRemainderIntegral B P i
    (strong w B A P i) t‖ ≤ R η n
  card : ∀ i, (strong w B A P i).card < 2*bulkK0 w.β
  trace : ∀ i j, i ≠ j → bulkWeight P B.T A i j ≤ (n:ℝ)^η → ∀ t ∈ Icc 0 P.t₁,
    P.I_int i j (Icc 0 t) ≤ R η n

open CoulombR3.Section4.Marginal (trial)
variable {F : FlowData a σ} {cal : Calibration F.base} {b₀ : Graph.Settings} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}

lemma actual (h : Response.Sample F w cal b₀ Λ β d M ε D Z H hn hc) : Actual F.base P := by
  obtain ⟨_,_,_,g⟩ := h.actual
  exact ⟨h.physical,h.data.stop,_,_,trial F.extended n,_,_,g.orbit⟩

def AllReady (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (b₀ : Graph.Settings) (Λ : Finset ℝ) (d M ε D Z η : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {H : Full n} {β : ℝ},
    Response.Sample F w cal b₀ Λ β d M ε D Z H hn hc → Ready w F.base b₀.A η P

theorem ready (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (b₀ : Graph.Settings) (Λ : Finset ℝ) (d M ε D Z : ℝ)
    (h : w.γ < η) (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n → AllReady F w cal b₀ Λ d M ε D Z η n := by
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof.{0} F.base w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC b₀.A b₀.ap w.c w.hc
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3,bulk_middle h cp,
    trace_middle (w.hβ.trans (w.hβγ.trans h)) (bulkTraceConst_pos F.base w.β)
      b₀.ap] with n hn n3 m q term P hn' hc H β x
  obtain ⟨_,p,v,g⟩ := x.actual
  have e := (g.endpoint delta term).2.2
  have sys : IsPhysicalSystem F.base (trial F.extended n) p.val P.t₁ P := g.orbit
  obtain ⟨co,groups,rem,_⟩ := ok n hn _ _ _ _ sys v.start.state v.start.sep v.start.probe e.tree e.arms
  have a := isBulkAdmissible_bulkStrongNeighbors _ w.β w.hβ co
  refine ⟨?_,fun i => (a i).2.2,?_⟩
  · intro i t ht
    exact (rem i _ (a i) t ht.1 ht.2).trans (m t (ht.2.trans (sys.2.1.trans F.base.hT_le_one)))
  intro i j ne low t ht
  apply (localPair_trace_of_bulk sys n3 b₀.ap groups ne ht).2.trans
  rw [x.data.size]
  exact q _ low

end
end CoulombR12.Restore
