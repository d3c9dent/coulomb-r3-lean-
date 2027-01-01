import CoulombR12.TwoMotion.Align

/-! One comparison bound along the full stopped interval and the initial phase box used by the rank estimate. -/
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

structure Range (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (n : ℕ) : Prop where
  u : Uniform F w A n
  b : ∀ h : History F w A n μ₀, Binned.Bound F w A h.P
  pn : 1 ≤ (n:ℝ)

theorem range (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (small : w.γ < μ₀/2) (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ n in atTop, Range F w A n := by
  filter_upwards [uniform F w A small,Binned.bounded F w A delta,eventually_ge_atTop 1] with n u b pn
  exact ⟨u,fun h => b h.tr h.start h.term,by exact_mod_cast pn⟩

variable (u : Range F w A n) (host : h.G = Seeds.graphOf r) (low : h.o = none)
    (aligned : Pinned h p₀ y₀ d) (md : d ≤ μ₀)
    (card : Fintype.card r.J.verts ≤ k) (room : H₀ F w k ≤ H)
include u host low aligned md card room
lemma trace : follows h r H (allFree F r.J.verts) (TwoObserved.free F p₀ y₀) := by
  have pn := u.pn
  have ep := VelocityPath.fee_pos F w
  have p := boxScaleP0_pos (d:=d) (zero_lt_one.trans_le pn)
  have g := CycleShift.tame (show h.P.t₁ ≤ σ from h.tr.first.mem.2)
    (fun y => follow u.u low (TwoObserved.coded h host y)) aligned.align
    (by positivity) (by positivity) card
  intro y t ht
  rw [orbit F p₀ y₀ y ⟨ht.1,ht.2.trans h.tr.first.mem.2⟩]
  refine (g y t ht).trans (le_trans ?_ (mul_le_mul_of_nonneg_right room
    (show 0 ≤ thick μ₀ n by unfold thick;positivity)))
  unfold H₀
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (box_small pn md)
    (by norm_num)) (mul_le_mul_of_nonneg_left (powers pn) ep.le))
    (pow_nonneg (zero_le_one.trans (amp_ge F)) _)

lemma enclosure (hp : 0 ≤ H) (cap : H + spanR F.base w.β ≤ R) :
    TwoObserved.free F p₀ y₀ ∈ Lag.boxPhase R _ := by
  have step := trace u host low aligned md card room
  have zero : (0:ℝ) ∈ Icc (-a) h.P.t₁ := ⟨neg_nonpos.mpr F.ha.le,h.tr.pos.le⟩
  have tiny : thick μ₀ n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos u.pn
    (by norm_num [μ₀,Tree.d₀,Fan.η])
  intro y
  have q := step y 0 zero
  rw [orbit F p₀ y₀ y ⟨zero.1,zero.2.trans h.tr.first.mem.2⟩,CycleVisit.initial] at q
  have f : actual h.P (code r y) 0 = history h.P 0 (code r y) := by
    simp [actual,castPin,PinMoment.pin]
  rw [f] at q
  have l := VelocityPath.bounded (u.b h) h.hn (code r y) ⟨le_rfl,h.tr.pos.le⟩
  have v := (norm_le_norm_sub_add _ (history h.P 0 (code r y))).trans
    ((add_le_add (q.trans (mul_le_of_le_one_right hp tiny)) l).trans cap)
  exact Lag.box_mem.mpr ⟨(norm_fst_le _).trans v,(norm_snd_le _).trans v⟩

end
end CoulombR12.TwoMotion
