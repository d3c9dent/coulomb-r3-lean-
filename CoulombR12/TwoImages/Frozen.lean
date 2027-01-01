import CoulombR12.TwoImages.Free
import CoulombR12.TwoUpper.Center

/-! The high change is injective after retaining the heavy pin, both dates and one initialization. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoImages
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
variable {n k : ℕ} {a σ H D d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {B : SimpleGraph V}
    {s : Slots B (I ⊕ Fin 2)} {y : PhasePoint}
    {U : Full n} {r : Route w U} {g : Mount r}
variable {φ ψ : Fin 2 → ℝ} {u v : I → ℝ} {x y₀ : Config I}
    {p₀ : Seat r} {c : Pick r}
    {j : RoughPin} {p₁ p₂ : Others g.slot → RoughPin} {x₀ x₁ : PhasePoint} {m₀ : ℝ}

open TwoUpper (Base tailPins)
open TwoObserved (planted)
set_option synthInstance.maxSize 2200
variable {x₂ y₂ : Retained (Core r.q r.J)}

lemma recover (F : FlowData a σ) (cal : Calibration F.base) (Y : ℝ) (g : Mount r)
    (j : RoughPin) (x : PhasePoint) (p : Others g.slot → RoughPin) (i : Others g.slot) :
    let L := (TwoObserved.scene F cal Y g j x).lines (planted F cal Y g j x p)
    L (g.old i.val) (clocks p i) - L (g.before (g.old i.val)) (clocks p i) = (p i).2 := by
  have m := g.toFrame.reads i.property (Monitor.clock F) F.field (TwoUpper.paths F cal Y g (j,x))
    (merge g.slot j p)
  rw [merge_other] at m
  exact m

lemma planted_inj (e : clocks p₁ = clocks p₂)
    (m : planted F cal Y g j x₀ p₁ = planted F cal Y g j x₀ p₂) : p₁ = p₂ := by
  funext i
  apply Prod.ext (congrFun e i)
  have a := recover F cal Y g j x₀ p₁ i
  dsimp only at a
  rw [m,e] at a
  exact a.symm.trans (recover F cal Y g j x₀ p₂ i)

def frozen (F : FlowData a σ) (cal : Calibration F.base) (Y : ℝ)
    (g : Mount r) (c : Pick r) (z : Retained (Core r.q r.J)) : Base × Joint r.J.verts :=
  let j := z.1.1 g.slot
  let p := tailPins g z.1.1
  ((j,z.1.2),planted F cal Y g j z.1.2 p,(aside g c).allTimes (clocks p) z.2)

lemma frozen_m : Measurable (frozen F cal Y g c) := by
  have a : Measurable (fun z : Retained (Core r.q r.J) => (z.1.1 g.slot,z.1.2)) :=
    ((measurable_pi_apply _).comp measurable_fst.fst).prodMk measurable_fst.snd
  have p : Measurable (fun z : Retained (Core r.q r.J) => tailPins g z.1.1) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_fst.fst
  exact a.prodMk ((TwoUpper.planted_m (F:=F) (g:=g) (cal:=cal) (Y:=Y) a p).prodMk
    ((aside g c).allTimes_m.comp ((Paper.clocks_m.comp p).prodMk measurable_snd)))

lemma frozen_inj : Injective (frozen F cal Y g c) := by
  rintro ⟨⟨p,x⟩,l⟩ ⟨⟨q,y⟩,d⟩ e
  dsimp only [frozen] at e
  obtain ⟨⟨a,rfl⟩,h,j⟩ := (Prod.mk.inj e).imp Prod.mk.inj Prod.mk.inj
  obtain ⟨t,rfl⟩ := times (aside g c) j
  rw [a] at h
  have b := planted_inj t h
  have k : p = q := by
    calc
      p = merge g.slot (p g.slot) (tailPins g p) := (merge_all ..).symm
      _ = merge g.slot (q g.slot) (tailPins g q) := by rw [a,b]
      _ = q := merge_all ..
  rw [k]

lemma fixed_image {K : Set (Retained (Core r.q r.J))} (u : MeasurableSet K) :
    MeasurableSet (frozen F cal Y g c '' K) :=
  u.image_of_measurable_injOn frozen_m frozen_inj.injOn

end
end CoulombR12.TwoImages
