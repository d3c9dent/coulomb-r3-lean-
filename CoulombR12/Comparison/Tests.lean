import CoulombR12.Comparison.Layers

/-! Use exactly the same middle compact set and the same coarse radius in the stopping test and in the integrated launch bound. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

variable (F) (S : Threshold W (Initial.law F.extended))

def monitor (c d D : ℝ) (m n : ℕ) : Monitor.Targets :=
  ⟨region F S c n 2,bound F c,d,D,m⟩

theorem monitor_valid (cp : 0 < c) (dn : 0 ≤ D) (d : ℝ) (m n : ℕ) :
    (monitor F S c d D m n).Valid :=
  ⟨range F S cp n 2 (by decide),dn⟩

structure Check (c d D C : ℝ) (n : ℕ) : Prop where
  cp : 0 < c
  dn : 0 ≤ D
  lag : d ≤ Local.localTime F.M
  scale : Sizes F.toDensity a C n
  buffer : growth F.toDensity * drift n ≤ c * S.s n
  initial : (n:ℝ)^Jump.freeExp + error n ≤ c*S.s n

theorem checks (cp : 0 < c) (dn : 0 ≤ D) (dl : d ≤ Local.localTime F.M) (cn : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, Check F S c d D C n := by
  filter_upwards [gap F S cp, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (scales F.toDensity F.ha.le cn)] with n w u
  exact ⟨cp,dn,dl,u,w.1,w.2⟩

namespace Check
variable {F S} (w : Check F S c d D C n)

def gate (m : ℕ) : Gate F.toDensity :=
  ⟨region F S c n 1,region F S c n 2,bound F c,d,D,m,LaunchTest.coarse n,
    radius n,drift n,LaunchTest.tolerance n,range F S w.cp n 1 (by decide),w.dn,
    Real.rpow_nonneg (by positivity) _,Real.rpow_nonneg (by positivity) _,
    Real.rpow_nonneg (by positivity) _,w.lag,
    fun _ h _ e => S.next_layer h (e.trans w.buffer),w.scale.small⟩

theorem compatible (m : ℕ) : Jump.Compatible (w.gate m) n := ⟨rfl,w.scale.free⟩

theorem initial_phase (m : ℕ) {z v : PhasePoint} (hv : v ∈ Initial.inner F S n)
    (e : dist z v ≤ error n) :
    Jump.padded (w.gate m).inner ((n:ℝ)^Jump.freeExp) z :=
  padded F S w.initial hv e

end Check

end
end CoulombR12.Comparison
