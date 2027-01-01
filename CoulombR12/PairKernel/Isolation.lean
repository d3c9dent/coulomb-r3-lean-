import CoulombR12.PairKernel.Facts

/-! Derive the two separate residual bounds from the original common stop and graph tests. -/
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

def Tested (B : VlasovBackground) (A : Graph.Settings) (U : Calibration B)
    (P : GroupSystem n) :=
  ∀ e : LocalEdge P, (∀ f : LocalEdge P, e.Adj f →
    mass B A f ≤ P.N^(1-ι₀/2)*e.initialScale^2) → Individual.Isolated B e U.tol

def Isolates (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (n : ℕ) :=
  ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {D Z : ℝ} {Λ : Finset ℝ} {w₀ : Monitor.Targets},
    Monitor.Stopped F w A D Z Λ w₀ hn hc x →
    Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
    w.δ' ≤ w.p.deltaStar → Graph.Terminal w D Z n → Tested F.base A cal P

lemma ip : 0 < ι₀ := by norm_num [ι₀,μ₀,Tree.d₀,Fan.η]

theorem isolates (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) :
    ∀ᶠ n : ℕ in atTop, Isolates F w A cal n := by
  let k := 2*(bulkK0 w.β : ℝ)*bulkTraceConst F.base w.β
  have hk : 0 ≤ k := by unfold k; positivity [bulkTraceConst_pos F.base w.β]
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof.{0} F.base w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A.A A.ap w.c w.hc
  obtain ⟨m₀,cut⟩ := bulk_exists_log_pow_le_rpow (half_pos ip) 1
    (k^2*A.A/(cal.tol/2)^2) (by positivity [A.ap])
  filter_upwards [eventually_ge_atTop n₀,Restoration.bulk_middle w.hγ cp,
    eventually_ge_atTop m₀, Fan.absorb (2/(cal.tol/2))
      (by norm_num : -(1/2:ℝ)+1/20 < -(1/3:ℝ))] with n hn m nh u
  intro P n3 hc x D Z Λ w₀ tr start delta term e adj
  have endp := (tr.endpoint delta term).2.2
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val P.t₁ P := tr.orbit
  obtain ⟨co,groups,rem,_⟩ := ok n hn _ _ _ _ sys start.state start.sep start.probe endp.tree endp.arms
  have v := (localPair_trace_of_bulk sys n3 A.ap groups e.property.2.2
    (left_mem_Icc.mpr tr.pos.le)).1
  have q₀ : 0 < e.initialScale := tr.setup.toSetup.pos e
  have rr i V₀ (hA : IsBulkAdmissible (bulkStrongGraph P σ A.A w.β) (bulkK0 w.β) i V₀)
      (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
      ‖bulkRemainderIntegral F.base P i V₀ t‖ ≤ R (1/20) n :=
    (rem i _ hA t ht.1 ht.2).trans (m t (ht.2.trans (sys.2.1.trans F.base.hT_le_one)))
  refine (Individual.both sys n3 A.ap A.tp co groups rr e adj).trans ?_
  have cc := cut n nh
  rw [pow_one,←tr.setup.size] at cc
  have hh := Residence.impulse P.hN hk q₀ (half_pos cal.ep) cc
  change 2*R _ _ + k*_ ≤ cal.tol*e.initialScale
  have zz := mul_le_mul_of_nonneg_left v (half_pos cal.ep).le
  rw [tr.setup.size] at zz
  change cal.tol/2*(n:ℝ)^(-(1/3:ℝ)) ≤ cal.tol/2*e.initialScale at zz
  rw [div_mul_eq_mul_div,div_le_iff₀' (half_pos cal.ep)] at u
  unfold R
  linarith only [u,zz,hh]

end
end CoulombR12.PairKernel
