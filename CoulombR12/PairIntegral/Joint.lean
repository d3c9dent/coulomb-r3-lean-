import CoulombR12.LaunchPrice.Joint

/-! Specify the conditional pair integral and prove the Fubini identities once for all Borel sections. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairIntegral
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

abbrev Pair := PhasePoint → ℝ → ℝ → ℝ≥0∞

def joint (f : Pair) (e : PhasePoint × ℝ × ℝ) := f e.1 e.2.1 e.2.2

def Borel (f : Pair) := Measurable (joint f)

def cost (I : Set ℝ) (f : Pair) :=
  ∫⁻ y, ∫⁻ s in I, ∫⁻ t in I, f y s t

variable {f g h : Pair}

lemma mono (a : MeasurableSet I)
    (p : ∀ y s t, s ∈ I → t ∈ I → f y s t ≤ g y s t) :
    cost I f ≤ cost I g := by
  apply lintegral_mono
  intro y
  apply setLIntegral_mono' a
  intro s k
  exact setLIntegral_mono' a (fun t u => p y s t k u)

lemma Borel.make (b : Borel f) {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → PhasePoint} {S U : Ω → ℝ} (y : Measurable Y)
    (s : Measurable S) (u : Measurable U) :
    Measurable fun w => f (Y w) (S w) (U w) :=
  Measurable.comp (show Measurable (joint f) from b) (y.prodMk (s.prodMk u))

lemma Borel.add (b : Borel f) (c : Borel g) : Borel (fun y s t => f y s t+g y s t) :=
  Measurable.add (show Measurable (joint f) from b) (show Measurable (joint g) from c)

lemma Borel.sum (b : Borel f) (I : Set ℝ) :
    cost I (fun y s t => f y s t + g y s t) = cost I f + cost I g := by
  have j (y : PhasePoint) (s : ℝ) : Measurable (f y s) :=
    b.make measurable_const measurable_const measurable_id
  have k (y : PhasePoint) : Measurable (uncurry (f y)) :=
    b.make measurable_const measurable_fst measurable_snd
  have m : Measurable (uncurry fun y s => ∫⁻ t in I, f y s t) :=
    (b.make measurable_fst.fst measurable_fst.snd measurable_snd).lintegral_prod_right'
  have h (y : PhasePoint) : Measurable fun s => ∫⁻ t in I, f y s t :=
    (k y).lintegral_prod_right'
  unfold cost
  simp_rw [lintegral_add_left (j _ _),lintegral_add_left (h _)]
  exact lintegral_add_left m.lintegral_prod_right' _

lemma outer (b : Borel f) (I : Set ℝ) :
    cost I f = ∫⁻ s in I, ∫⁻ y, ∫⁻ t in I, f y s t := by
  have m : Measurable (uncurry fun y s => ∫⁻ t in I, f y s t) :=
    (b.make measurable_fst.fst measurable_fst.snd measurable_snd).lintegral_prod_right'
  exact lintegral_lintegral_swap (f:=fun y s => ∫⁻ t in I, f y s t) m.aemeasurable

lemma times (b : Borel f) (I : Set ℝ) :
    cost I f = ∫⁻ s in I, ∫⁻ t in I, ∫⁻ y, f y s t := by
  rw [outer b]
  apply lintegral_congr
  intro s
  have j : Measurable (uncurry fun y t => f y s t) :=
    b.make measurable_fst measurable_const measurable_snd
  exact lintegral_lintegral_swap (f:=fun y t => f y s t) j.aemeasurable

lemma flip (b : Borel f) (I : Set ℝ) :
    cost I (fun y s t => f y t s) = cost I f := by
  apply lintegral_congr
  intro y
  have j : Measurable (uncurry (f y)) := b.make measurable_const measurable_fst measurable_snd
  exact (lintegral_lintegral_swap (f:=f y) j.aemeasurable).symm

lemma as_product (b : Borel f) (I : Set ℝ) :
    cost I f = ∫⁻ k : PhasePoint × ℝ, (∫⁻ t in I, f k.1 k.2 t)
        ∂(volume.prod (volume.restrict I)) := by
  have m : Measurable (uncurry fun y s => ∫⁻ t in I, f y s t) :=
    (b.make measurable_fst.fst measurable_fst.snd measurable_snd).lintegral_prod_right'
  exact (lintegral_prod _ m.aemeasurable).symm

end
end CoulombR12.PairIntegral
