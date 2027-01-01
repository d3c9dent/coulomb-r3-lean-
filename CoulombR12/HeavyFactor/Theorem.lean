import CoulombR12.HeavyFactor.Family

/-! The full heavy comparison estimate, with the original mass bin, imposed anchor time, and both chord dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.HeavyFactor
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
open HeavySetup (Origin)
open TwoScales (Index Table form Before TreeBins anchored)
open TwoImages (Centered Retained centers lift frozen)
open TwoObserved (rad fixedJoint)
open TwoUpper (tailPins)
open TwoWeights (amount event localFactor)
set_option synthInstance.maxSize 2700
variable {n k : ℕ} {a σ D d M Q m₀ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₁}
    {U : Full n} {r : Route w U} {g : Mount r} {c : Pick r}
    {a₀ : Index n (Others g.slot)} {r₀ : Others g.slot → Bool}
    {v : TreeVolume.Times r.q} {z : TwoWeights.omitted r → ℝ}
    {y₀ : Config (Core r.q r.J)} {x₀ : PhasePoint} {T : Set (Pins.Times n)}
    {i : Table F r a₀ r₀ 1 μ₁ D}
    {t₀ : (Core r.q r.J → RoughPin) → ℝ} {C : ℝ≥0∞}

/-- R12 l:twoint, heavy case. The band width m₀ is fixed before n.
The estimates hold simultaneously for every mass exponent M, every Q
and all the original compact projections. In particular the cost of
initializing the measured pair is Q² and its retained weight gives N⁻ᴹ. -/
theorem lemma_twoint_high (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (sup : cal.Supply.{0} w.β)
    (bar : A.Tbar = a) (small : w.γ < μ₁) (delta : w.δ' ≤ w.p.deltaStar)
    (mp : 0 ≤ m₀) (fine : A.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀) (k : ℕ) :
    ∃ C J : ℝ≥0∞, C ≠ ⊤ ∧ J ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {U : Full n} {r : Route w U} {g : Mount r} {D d M Q : ℝ}
        {r₀ : Others g.slot → Bool} (u : Family g cal A r₀ D d m₀ M Q),
        Fintype.card r.J.verts ≤ k → 0 ≤ D → 3*D ≤ μ₁ → 0 < Q → Q ≤ 2 →
        let I₂ := models u
        (∃ f, Bounds u f ∧ volume F w A g r₀ D f ≤
          C * TwoPowers.log n ^ (3*k+9) * TwoPowers.power n w μ₁ *
            TwoPowers.inverse n M * ENNReal.ofReal (Q^2) * I₂) ∧
        I₂ ≤ J * ENNReal.ofReal (TwoIntegral.DM n M / (Residence.thin μ₁ n * Q)^2) := by
  have yn := zero_le_one.trans (boundsR F.base w.β).1
  obtain ⟨C,c,t⟩ := TwoUpper.volumes F w A cal sup bar yn mp fine wide k
  obtain ⟨J,j,l⟩ := TwoUpper.model_bound F w A cal sup (H:=1) le_rfl yn mp fine wide k
  refine ⟨TwoPowers.upperConstant F w A k C,J,TwoPowers.upper_fin c,j,?_⟩
  filter_upwards [TwoFee.available F w A cal sup A.tp,HeavySetup.uniform F w A small delta,
    boxes,TwoObserved.range w F cal A yn mp fine wide k,t,l] with n b q v rg r₁ j₁
  intro U r g D d M Q r₀ u card dn ds qp qu
  have m : Sizes F w A n D := ⟨b,q,v D ds,dn,by linarith⟩
  exact ⟨heavy m rg r₁ card qp u,iSup_le fun i => j₁ ((u i).block m) qp qu card⟩

end
end CoulombR12.HeavyFactor
