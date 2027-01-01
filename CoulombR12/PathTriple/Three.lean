import CoulombR12.PathTriple.Small

/-! Keep the two actual launch conditions until one of the two large gaps or a triple of close dates is selected. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathTriple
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
open PairIntegral (raw raw_m edge edge_m mass)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E A B : ℝ}

open PathPair (restricted fee)
variable (b₀ : Rules F C n) (i j k : Bin n C) (x w : PhasePoint)

def section₁ : Triple := last F k w (fun z => restricted b₀ i j 0 x z)
def section₂ : Triple := first F i x (fun y => restricted b₀ j k 0 y w)

lemma first_m : Borel (section₁ b₀ i j k x w) :=
  (PathPair.restricted_m b₀ i j 0 measurable_const measurable_fst measurable_snd.fst
    measurable_snd.snd.fst measurable_snd.snd.snd.fst).mul
      (edge_m F k measurable_snd.fst measurable_const measurable_snd.snd.snd.snd)

lemma last_m : Borel (section₂ b₀ i j k x w) :=
  (edge_m F i measurable_const measurable_fst measurable_snd.snd.fst).mul
    (PathPair.restricted_m b₀ j k 0 measurable_fst measurable_snd.fst measurable_const
      measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd)

def path : Triple := fun y z s t v =>
  if admitted b₀ i j x y z s t ∧ admitted b₀ j k y z w t v then
    raw F i j x z y s t * edge F k z w v else 0

lemma path_meas {Ω : Type*} [MeasurableSpace Ω]
    {X Y Z U : Ω → PhasePoint} {S G V : Ω → ℝ}
    (a : Measurable X) (b : Measurable Y) (c : Measurable Z) (d : Measurable U)
    (s : Measurable S) (t : Measurable G) (v : Measurable V) :
    Measurable fun w => path b₀ i j k (X w) (U w) (Y w) (Z w) (S w) (G w) (V w) :=
  Measurable.ite ((FreeLaunch.admitted_m b₀ i j a b c s t).inter
      (FreeLaunch.admitted_m b₀ j k b c d t v))
    (((edge_m F i a b s).mul (edge_m F j b c t)).mul (edge_m F k c d v)) measurable_const

lemma path_bound (y z : PhasePoint) (s t v : ℝ) :
    path b₀ i j k x w y z s t v ≤ last F k w (fun z => raw F i j x z) y z s t v := by
  unfold path
  split
  · exact le_rfl
  exact bot_le

lemma divide (y z : PhasePoint) (s t v : ℝ) :
    path b₀ i j k x w y z s t v ≤ section₁ b₀ i j k x w y z s t v +
      (section₂ b₀ i j k x w y z s t v + cluster F i j k x w y z s t v) := by
  unfold path
  split
  next h =>
    rcases le_or_gt (gap n) |t-s| with a|a
    · apply le_add_right
      have u : PathPair.eligible b₀ i j 0 x y z s t := ⟨h.1,.inl a⟩
      rw [section₁,last,restricted,PairIntegral.keep,ite_eq_left u]
    apply le_add_left
    rcases le_or_gt (gap n) |v-t| with b|b
    · apply le_add_right
      have u : PathPair.eligible b₀ j k 0 y z w t v := ⟨h.2,.inl b⟩
      rw [section₂,first,restricted,PairIntegral.keep,ite_eq_left u,raw,raw,mul_assoc]
    apply le_add_left
    rw [cluster,short,ite_eq_left (dates_mem a b)]
  exact bot_le

end
end CoulombR12.PathTriple
