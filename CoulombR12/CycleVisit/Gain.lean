import CoulombR12.CycleRate.Tree

/-! Motion estimates on the whole signed-time interval by restarting from the actual encounter time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleVisit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag CycleLocal Returns
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleLong (trueTime)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d J E s t p q u v : ℝ} {P : V → PhasePoint}
  {F : FlowData a T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}
  {Z Z' : PhasePoint} {h : Layout D I} {i j : V} {Y : Config I}

def coast (F : FlowData a T) := orbit F.toDensity 0
def gain (F : FlowData a T) :=
  Real.exp (max 1 (Window.canonical F.toDensity).lip * (T - (-a)))

lemma gp (F : FlowData a T) : 0 < gain F := Real.exp_pos _

lemma pos (F : FlowData a T) (h : 0 ≤ s) :
    coast F s = F.toDensity.move 0 s := by rw [coast,direct _ _ h,Force.zero_go]

lemma travel_bound (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (Z Z' : PhasePoint) :
    ‖coast F t Z - coast F t Z'‖ ≤ gain F * ‖coast F s Z - coast F s Z'‖ := by
  simp only [coast,orbit_eq F 0 hs,orbit_eq F 0 ht,run]
  let B := Window.canonical F.toDensity
  have m := (B.flow_uniform_lip hs ht (extInt (0:Force T))).norm_sub_le
    ((run F 0).atPhase Z s) ((run F 0).atPhase Z' s)
  unfold run at m
  rw [B.flow_restart (zero_mem F) hs ht,B.flow_restart (zero_mem F) hs ht] at m
  exact m

lemma initial (F : FlowData a T) (Z : PhasePoint) : coast F 0 Z = Z := by
  rw [coast,orbit_eq F 0 (zero_mem F)]
  exact (run F 0).initial (zero_mem F) Z

lemma travel (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (Z Z' : PhasePoint) :
    ‖(coast F t Z - coast F t Z').1 - (coast F s Z - coast F s Z').1‖ ≤
      gain F * ‖coast F s Z - coast F s Z'‖ * |t-s| := by
  let B := Window.canonical F.toDensity
  let U := (run F 0).atPhase
  let d := fun r => U Z r - U Z' r
  let W := fun r => B.value r (U Z r).1 - B.value r (U Z' r).1
  obtain ⟨v,w,h⟩ := B.short_difference (zero_mem F) (extInt (0:Force T)) Z Z'
  have e : d t - d s = ∫ u in s..t, ((d u).2,W u) := h s hs t ht
  rw [show coast F t = fun x => U x t from funext (orbit_eq F 0 ht),
    show coast F s = fun x => U x s from funext (orbit_eq F 0 hs)]
  have b := uIcc_subset_Icc hs ht
  have j : IntegrableOn (fun u => ((d u).2,W u)) (Icc (-a) T) := v.snd.integrableOn_Icc.prodMk w
  have i : IntervalIntegrable (fun u => ((d u).2,W u)) volume s t :=
    (j.mono_set b).intervalIntegrable
  let fst := ContinuousLinearMap.fst ℝ R3 R3
  change ‖fst (d t - d s)‖ ≤ _
  rw [e,← fst.intervalIntegral_comp_comm i]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro x m
  have g := b (uIoc_subset_uIcc m)
  have l := travel_bound F hs g Z Z'
  simp only [coast,orbit_eq F 0 hs,orbit_eq F 0 g] at l
  exact (norm_snd_le (d x)).trans l

end
end CoulombR12.CycleVisit
