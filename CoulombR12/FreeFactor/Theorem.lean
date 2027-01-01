import CoulombR12.FreeFactor.Family

/-! Uniform local integral bound from the paper data and compact restrictions, together with its model estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeFactor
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
open TwoScales (Index Table form Before TreeBins treeRate)
open TwoLower (Origin Sizes)
open TwoWeights (amount event localFactor)
open TwoImages (Retained)
set_option synthInstance.maxSize 2500
variable {n k : ℕ} {a σ H D d M R ε : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₀}
    {U : Full n} {r : Route w U} {p₀ : Seat r} {c : Pick r}
    {a₀ : Index n (Core r.q r.J)} {r₀ : Core r.q r.J → Bool}
    {v : TreeVolume.Times r.q} {z : TwoWeights.omitted r → ℝ}
    {y₀ : Config (Core r.q r.J)} {T : Set (Pins.Times n)}
    {i : Table F r a₀ r₀ H μ₀ D}

/-- R12 l:twoint, low case. The exponent includes δ_A; all other
losses are given explicitly as a constant times (log n)^(3k+6). The
model supremum is over the very same choices of scales and witnesses.
Here ε denotes a' in eq:laglow. -/
theorem lemma_twoint_low (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (sup : cal.Supply.{0} w.β)
    (small : w.γ < μ₀/2) (delta : w.δ' ≤ w.p.deltaStar) (k : ℕ) :
    ∃ C J : ℝ≥0∞, C ≠ ⊤ ∧ J ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {U : Full n} {r : Route w U} {p₀ : Seat r} {D d M ε : ℝ}
        {r₀ : Core r.q r.J → Bool}
        (u : Family p₀ cal A r₀ (TwoMotion.H₀ F w k) D d M ε),
        Fintype.card r.J.verts ≤ k → D ≤ μ₀ →
        let I₂ := models u (zero_le_one.trans (TwoMotion.H₀_ge F w k))
        (∃ f, Bounds u f ∧ volume F w A r₀ (TwoMotion.H₀ F w k) D f ≤
          C * TwoPowers.log n ^ (3*k+6) * TwoPowers.power n w μ₀ * I₂) ∧
        I₂ ≤ J * ENNReal.ofReal ((Residence.thin μ₀ n)⁻¹ * (n:ℝ)^(1/3+μ₀+2*ε)) := by
  by_cases gp : 0 < (w.g:ℝ)
  · have hp := zero_le_one.trans (TwoMotion.H₀_ge F w k)
    obtain ⟨J,j,t⟩ := TwoLower.model_bound F w A cal sup hp (pos F w k) k gp
    refine ⟨TwoPowers.lowerConstant F w A k,J,TwoPowers.lower_fin,j,?_⟩
    filter_upwards [TwoFee.available F w A cal sup A.tp,
      TwoMotion.range F w A small delta,t] with n b c q
    intro U r p₀ D d M ε r₀ u card du
    have m : Sizes F w A n k D (TwoMotion.H₀ F w k) (radius F w k) :=
      ⟨b,c,du,le_rfl,le_rfl⟩
    exact ⟨free m card u,iSup_le fun i => q ((u i).block m card) card⟩
  refine ⟨0,0,by simp,by simp,Eventually.of_forall ?_⟩
  intro n U r
  exact (gp (by exact_mod_cast Nat.zero_lt_of_lt r.small)).elim

end
end CoulombR12.FreeFactor
