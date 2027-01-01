import CoulombR12.PairIntegral.Paid

/-! Use the joint volume of the first phase and its time. A far hit is impossible off this set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SeparatedLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (Pair cost raw raw_m edge active upper keep Borel kept_m Paid)
open FreeLaunch (Rules Target admitted record)
open FreeDwell (cap factor duration tube slab)
open LaunchTest (tolerance)

variable (b₀ : Rules F C n) (i j : Bin n C)

def stage (x z : PhasePoint) :=
  {k ∈ record b₀ (C*i.p) x z | Target b₀ z}

lemma stage_m (x z : PhasePoint) : MeasurableSet (stage b₀ i x z) :=
  (FreeLaunch.recorded b₀ (C*i.p) x z).inter (MeasurableSet.const _)

lemma stage_vol (x z : PhasePoint) :
    volume (stage b₀ i x z) ≤
      ENNReal.ofReal (unitBallVolumeR3*(2*(C*i.p))^3*tolerance n) := by
  by_cases h : Target b₀ z
  · exact (measure_mono (show stage b₀ i x z ⊆ record b₀ (C*i.p) x z from fun _ e => e.1)).trans
      (FreeLaunch.register_volume b₀ (mul_pos b₀.cp_pos i.pp).le x h)
  have r : stage b₀ i x z = ∅ := by ext; simp [stage,h]
  rw [r,measure_empty]
  exact bot_le

def far (x z : PhasePoint) : Pair :=
  keep (fun y s _ => (y,s) ∈ stage b₀ i x z) (raw F i j x z)

lemma far_m (x z : PhasePoint) : Borel (far b₀ i j x z) :=
  kept_m ((stage_m b₀ i x z).preimage (measurable_fst.prodMk measurable_snd.fst)) (raw_m ..)

lemma captured (h : admitted b₀ i j x y z s t) (l : 0 ≤ s) (r : 0 ≤ t)
    (g : b₀.d ≤ |t-s|) (fi : fine i) (fj : fine j)
    (k : raw F i j x z y s t ≠ 0) :
    far b₀ i j x z y s t = raw F i j x z y s t := by
  obtain ⟨tar,hit⟩ := FreeLaunch.hit b₀ i j h l r g fi fj
    (active F i (left_ne_zero_of_mul k)) (active F j (right_ne_zero_of_mul k))
  exact PairIntegral.kept (P:=fun y s _ => (y,s) ∈ stage b₀ i x z) ⟨hit,tar⟩

def ticket (x z : PhasePoint) (r : ℝ) :=
  (stage b₀ i x z).indicator (fun _ => ENNReal.ofReal r⁻¹)

lemma ticket_m (x z : PhasePoint) (r : ℝ) : Measurable (ticket b₀ i x z r) :=
  measurable_const.indicator (stage_m ..)

lemma ticket_price (x z : PhasePoint) (rp : 0 < r) :
    (∫⁻ k, ticket b₀ i x z r k ∂(volume.prod (volume.restrict (Icc (-a) T)))) ≤
      ENNReal.ofReal (r⁻¹ * (unitBallVolumeR3*(2*(C*i.p))^3*tolerance n)) := by
  rw [ticket,lintegral_indicator (stage_m ..),setLIntegral_const,
    ENNReal.ofReal_mul (inv_nonneg.mpr rp.le)]
  have l : (volume : Measure PhasePoint).prod (volume.restrict (Icc (-a) T)) ≤ volume := by
    rw [Measure.volume_eq_prod (α:=PhasePoint) (β:=ℝ)]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  exact mul_le_mul_right ((l _).trans (stage_vol b₀ i x z)) _

end
end CoulombR12.SeparatedLaunch
