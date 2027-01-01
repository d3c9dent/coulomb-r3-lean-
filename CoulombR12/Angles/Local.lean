import CoulombR12.Angles.Theorem

/-! All parts of p:local. The remaining stopping premise concerns
exactly the measured secondary peaks. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
namespace Angles
open Profile
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {B : VlasovBackground} {ε β : ℝ}
  {T Tbar A₀ C c Cq L Θ R ℓ N Q ν χ U V : ℝ}


open Individual
structure Local (B : VlasovBackground) (P : GroupSystem k) (ε Tbar A₀ : ℝ)
    (p : LocalTestParams) : Prop extends Conclusion B P ε Tbar A₀ p where
  large : ∀ e : LocalEdge P, P.N ^ (2*p.lam) ≤ (e.omega B.T Tbar A₀).real univ →
    Isolated B e ε
  classes : ∀ e : LocalEdge P, Isolated B e ε ∨
    (e.dStar Tbar).real univ ≤ P.N ^ (-p.a/2) ∨
      ((e.omega B.T Tbar A₀).real univ ≤ P.N ^ (4*p.sigma) ∧
        e.outsideMass B.T Tbar A₀ ≤ P.N ^ (-(1/1000:ℝ)))
  heavy : ∀ e : LocalEdge P, P.N ^ (7/10:ℝ) < (e.omega B.T Tbar A₀).real univ →
    signal B e P.t₁ ≤ P.N ^ (-(3/10:ℝ))

universe u
theorem Calibration.local_result {D : Calibration B} (supply : Calibration.Supply.{u} D β)
    {γ C₁ : ℝ} (p : LocalTestParams)
    (hγ : γ < 1/6) (hA : 0 < A₀) (hTbar : 0 < Tbar) (hC₁ : 0 ≤ C₁) :
    ∀ᶠ N : ℕ in atTop, ∀ {Ω : Type u} [MeasurableSpace Ω]
    {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ} {P : GroupSystem N},
    IsPhysicalSystem B S outcome s P →
    (let G := bulkStrongGraph P B.T A₀ β
     (∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β) ∧
     (∀ U, IsUnionOfOneOrTwoStrongComponents G U →
       FormsBulkTestGroupOn B P s (bulkKStar β) U) ∧
     (∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
       ‖bulkRemainderIntegral B P i A t‖ ≤
         C₁ * probeLog N * Real.sqrt (probeH N) * bulkRho N γ t)) →
    NoStrictPhysicalLocalTests P p B.T Tbar A₀ →
    (∀ e f : LocalEdge P, e.Adj f →
      (e.omega B.T Tbar A₀).real univ * (f.omega B.T Tbar A₀).real univ ≤
        P.N ^ (1+p.deltaStar)) →
    (∀ e : LocalEdge P, Isolated B e D.tol → cap e (cell B.T B.L0) p.nu) →
    Local B P D.tol Tbar A₀ p := by
  obtain ⟨x,hx⟩ := D.angular hTbar hA p
  obtain ⟨y,hy⟩ := Individual.large B (β:=β) p hγ hA hTbar hC₁ D.ep
  filter_upwards [eventually_ge_atTop (3:ℕ),eventually_ge_atTop y,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)]
    with N n r m Ω _ S w s P hP bulk tests tree caps
  obtain ⟨a,b,d⟩ := hy r hP bulk ⟨tests.weight,tests.slow,tests.spread⟩ tree
  have hz : (0:ℝ) ∈ Icc 0 P.t₁ := left_mem_Icc.mpr (hP.1.trans_eq hP.2.2.2.1.symm)
  have hq (e : LocalEdge P) : P.N ^ (-(1 / 3 : ℝ)) ≤ e.initialScale :=
    (localPair_trace_of_bulk hP n hA bulk.2.1 e.property.2.2 hz).1
  exact ⟨hx (by rw [hP.2.2.2.2.1]; exact m) hP.2.2.1 hq (supply hP bulk.2.1) a caps tests,
    a,b,d⟩

end Angles
end Passages
end
end CoulombR12
