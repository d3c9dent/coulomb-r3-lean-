import CoulombR12.TwoMotion.Coast

/-! Unmarked low edges imply the incident bulk bound and hence the velocity comparison. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoMotion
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
open CycleShift (amp amp_ge sep Follows Aligned Tame)
open TwoObserved (Data follows)
open VelocityTest (radExp)
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₀}
    {U : Full n} {r : Route w U} {c : Pick r} {p₀ : Seat r}
    {b : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H)}
    {p : Core r.q r.J → RoughPin} {z : TwoWeights.omitted r → ℝ}
    {v : TreeVolume.Times r.q} {y₀ : Config (Core r.q r.J)}
    {Z : r.J.verts → PhasePoint} {t₀ : Pins.Times n}

def Uniform (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (n : ℕ) :=
  ∀ h : History F w A n μ₀, VelocityPath.Controlled F w A μ₀ h.P

theorem uniform (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (small : w.γ < μ₀/2) : ∀ᶠ n in atTop, Uniform F w A n := by
  filter_upwards [VelocityPath.bound F w A small] with n b
  exact fun h => b h.tr h.start h.delta h.term

lemma external (o : h.o = none) {i : Fin n} (m : i ∈ h.G.verts) :
    ∀ j, i ≠ j → bulkWeight h.P σ A.A i j ≤ (n:ℝ)^μ₀ := by
  intro j q
  change bulkWeight h.P F.base.T A.A i j ≤ _
  rw [Graph.reads h.tr.setup.toSetup (B:=F.base) h.tr.first.mem.2 A h.hn h.hc i j q]
  let e := labels h.hn h.hc s(i,j)
  have t : name e = s(i,j) := labels_spec _ _ _ q
  have c : e.left ∈ h.G.verts ∨ e.right ∈ h.G.verts := by
    rcases Residence.same_at t with ⟨l,_⟩|⟨_,l⟩
    · exact .inl (l.symm ▸ m)
    exact .inr (l.symm ▸ m)
  have b := PairKernel.boundary h.tr h.final h.small h.mode e c (by rw [o];simp)
  rw [PairKernel.Light,h.count] at b
  exact b

def H₀ (F : FlowData a σ) (w : Coordinates.Range) (k : ℕ) :=
  amp F ^ k * (2 + VelocityPath.errorFee F w)

lemma H₀_ge (F : FlowData a σ) (w : Coordinates.Range) (k : ℕ) : 1 ≤ H₀ F w k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (amp_ge _))
    (by linarith [VelocityPath.fee_pos F w])

lemma follow (u : Uniform F w A n) (o : h.o = none) {i : Fin n} (m : i ∈ h.G.verts) :
    Follows F h.P i (VelocityPath.errorFee F w * (n:ℝ)^radExp μ₀ μ₀) :=
  CycleShift.follows (mul_nonneg (VelocityPath.fee_pos ..).le (by positivity))
    (VelocityPath.smooth (VelocityPath.physical h.tr) (u h)
      (by norm_num [μ₀,Tree.d₀,Fan.η]) (external o m))

lemma powers (pn : 1 ≤ (n:ℝ)) :
    (n:ℝ)^radExp μ₀ μ₀ ≤ thick μ₀ n :=
  Real.rpow_le_rpow_of_exponent_le pn (by norm_num [radExp,μ₀,Tree.d₀,Fan.η])

lemma box_small (pn : 1 ≤ (n:ℝ)) (m : d ≤ μ₀) : boxScaleP0 n d ≤ thick μ₀ n := by
  have v : 0 < (n:ℝ) := zero_lt_one.trans_le pn
  rw [boxScaleP0,←Real.rpow_add v]
  exact Real.rpow_le_rpow_of_exponent_le pn (by linarith)

end
end CoulombR12.TwoMotion
