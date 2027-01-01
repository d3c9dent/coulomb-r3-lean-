import CoulombR12.Primitive.Free

/-! The signed physical history and the error through a free shear. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable (Y : RoughLeg (Icc (-a) T) F.base.E g)
  (acc : Accurate l F r₁ u₀ B) (sig : Signal l B a T C u₀ i g)
open PinMoment Restoration

def phase (B : GroupSystem n) (i : Fin n) (t : ℝ) := castPin t (history B (pin t) i)

lemma truth (ht : 0 ≤ t) : phase B i t = (B.x i t,B.v i t) := by
  simp [phase,pin,castPin,max_eq_left ht,min_eq_right ht,history]

include sig in
lemma signed (hs : s ∈ Icc (-a) T) :
    ‖(phase B i s).1-Y.x s‖ + ‖(phase B i s).2-Y.v s‖ ≤
      2*delta (F:=F) B i Y (pin s) := by
  have low : -1 ≤ s := (neg_le_neg (F.haT.trans F.hT)).trans hs.1
  have b : |min s 0| ≤ 1 :=
    abs_le.mpr ⟨le_min low (by norm_num),(min_le_right ..).trans zero_le_one⟩
  let z := history B (pin s) i - path Y (pin s)
  change ‖(phase B i s - path Y s).1‖ + ‖(phase B i s - path Y s).2‖ ≤ _
  rw [free_leg Y sig hs,phase,←Kick.cast_sub]
  change ‖z.1+min s 0 • z.2‖+‖z.2‖ ≤ 2*(‖z.1‖+‖z.2‖)
  have f : ‖min s 0 • z.2‖ ≤ ‖z.2‖ := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) b
  exact (add_le_add (norm_add_le ..) le_rfl).trans (by linarith only [f,norm_nonneg z.1])

include sig in
lemma start (hs : s ∈ Icc (-a) T) (root : path Y s = phase B i s) :
    delta (F:=F) B i Y (pin s) = 0 := by
  have low : -1 ≤ s := (neg_le_neg (F.haT.trans F.hT)).trans hs.1
  rw [free_leg Y sig hs,phase] at root
  have k := Kick.shear_gap s (path Y (pin s)) (history B (pin s) i) low
  rw [root,sub_self,norm_zero,mul_zero] at k
  have t := sub_eq_zero.mp (norm_le_zero_iff.mp k)
  have x₁ := congrArg Prod.fst t
  have v₁ := congrArg Prod.snd t
  simp only [path,history] at x₁ v₁
  simp only [delta,x₁,v₁,sub_self,norm_zero,add_zero]

end
end CoulombR12.Primitive
