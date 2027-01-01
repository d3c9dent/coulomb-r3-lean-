import CoulombR12.TwoFee.Reading

/-! Transfer both signs of a chord to the comparison phases on the same stopped history. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoFee
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open TreeVolume Restoration PinMoment
open TwoChords
open TwoChords.Residence (base thick)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n : ℕ} {N c R a T A H s t r u x p q P Q d E μ M α δ : ℝ}
    {z y : PhasePoint} {b j : RoughPin} {w C W : ℝ≥0∞}

open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TwoChords.Paper (realPhase)
variable {U : GroupSystem n} {i j₁ : Fin n} {e : LocalEdge U}
    {B : VlasovBackground} {G : Graph.Settings}
open CoulombR3.Section4.Marginal (trial)
open CoulombR12.Tree (μ₀ μ₁)
open CoulombR12.TwoIntegral (History)
variable {σ : ℝ} {F : FlowData a σ} {w₀ : Coordinates.Range} {κ : Calibration F.base}
    {h : History F w₀ G n μ} {X Y : ℝ → PhasePoint}

def gate (F : FlowData a σ) (w₀ : Coordinates.Range) (H : ℝ) :=
  spanR F.base w₀.β + 4 + 2*H

def toll (F : FlowData a σ) (w₀ : Coordinates.Range) (G : Graph.Settings) (n : ℕ) :=
  fee n F.base.T G.Tbar G.A (spanR F.base w₀.β)

lemma gate_one (F : FlowData a σ) (w₀ : Coordinates.Range) (hp : 0 ≤ H) :
    1 ≤ gate F w₀ H := by unfold gate;linarith [(boundsR F.base w₀.β).1]

namespace Reading
variable {e : LocalEdge h.P} (v : Reading h e t p q) (k : Available F w₀ G n)
    (hp : 0 ≤ H) (l : (n:ℝ)^(-(4*w₀.α)) ≤ PairKernel.mass F.base G e)
    (nz : pulse F.base G e t ≠ 0)
include v k hp l nz

lemma chord_at (x : PairKernel.Admit a h.P H μ e.left X)
    (y : PairKernel.Admit a h.P H μ e.right Y) :
    Test (gate F w₀ H) (lifted n μ p) q (X t - Y t) ∧
    pulse F.base G e t ≤ charge n μ w₀.α * toll F w₀ G n * unit (lifted n μ p) q := by
  obtain ⟨m,b,r⟩ := v.ranges k
  have eq := pulse_eq (G:=G) (B:=F.base) (e:=e) h.tr.orbit.physical
    (h.tr.first.mem.2.trans F.base.hT_le_one) v.date.2
  have mp : 0 ≤ μ := by
    rcases h.range with rfl|rfl <;> norm_num [μ₁,μ₀,Tree.d₀,Fan.η]
  rw [eq] at nz ⊢
  obtain ⟨d,z⟩ := chord k.sample v.bin m h.tr.first.mem.2 nz le_rfl l mp b
  have g := nearby v.date x y
  rw [h.count] at g
  exact ⟨d.approx (by linarith [k.sample.rad]) (le_max_left ..) (le_max_right ..)
    r hp g,z⟩

lemma chord_pair (n₀ : VelocityTest.name e = s(i,j₁))
    (x : PairKernel.Admit a h.P H μ i X) (y : PairKernel.Admit a h.P H μ j₁ Y) :
    Test (gate F w₀ H) (lifted n μ p) q (X t - Y t) ∧
    pulse F.base G e t ≤ charge n μ w₀.α * toll F w₀ G n * unit (lifted n μ p) q := by
  rcases Residence.same_at n₀ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact v.chord_at k hp l nz x y
  obtain ⟨a,c⟩ := v.chord_at k hp l nz y x
  exact ⟨a.swap,c⟩
end Reading

end
end CoulombR12.TwoFee
