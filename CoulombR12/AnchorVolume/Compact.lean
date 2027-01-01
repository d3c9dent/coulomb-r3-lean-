import CoulombR12.AnchorFlight.Theorem
import CoulombR3.Section3.AnchorFastBill

/-! Simultaneous domination by the union of admissible initialization balls, divided by the volume of one ball. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Anchor.Model (smallVelocity smallVelocity_m)
open VelocityTest (area area_fin)
open Restoration (R Rp)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {N M Y Z C H A D L κ ξ ψ ρ η μ χ δ σ ε Q W S u s t r b a T : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V} {i : I}
  {ν : I → Measure RoughPin} {J K₁ K₂ v₀ : ℝ≥0∞}
  {E : Set (Config I × PhasePoint)} {g : (I → RoughPin) × PhasePoint → ℝ≥0∞}
  {p : I → RoughPin} {j : RoughPin} {q : Config I}

/-- The old variables, followed by the true first endpoint as one further
coordinate of a compact restriction. Different witnesses may have different
centres at the same old configuration. -/
def unionBalls (E : Set (Config I × PhasePoint)) (b : ℝ) :=
  {v : Config I × PhasePoint | ∃ c, (v.1,c) ∈ E ∧ ‖v.2-c‖ ≤ b}

/-- The projection drops exactly the old root. -/
def admits (E : Set (Config I × PhasePoint)) (b : ℝ) :=
  {v : (I → RoughPin) × PhasePoint | ∃ z, ((v.1,z),v.2) ∈ unionBalls E b}

lemma union_compact (h : IsCompact E) (b : ℝ) : IsCompact (unionBalls E b) := by
  let f := fun v : (Config I × PhasePoint) × PhasePoint => (v.1.1,v.1.2+v.2)
  have eq : unionBalls E b = f '' (E ×ˢ closedBall (0:PhasePoint) b) := by
    ext v
    constructor
    · rintro ⟨c,k,l⟩
      exact ⟨((v.1,c),v.2-c),⟨k,mem_closedBall_zero_iff.mpr l⟩,by simp [f]⟩
    rintro ⟨⟨⟨q,c⟩,u⟩,⟨a,d⟩,rfl⟩
    refine ⟨c,a,?_⟩
    simpa [f] using mem_closedBall_zero_iff.mp d
  rw [eq]
  exact (h.prod (isCompact_closedBall ..)).image
    (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd))

lemma admits_compact (h : IsCompact E) (b : ℝ) : IsCompact (admits E b) := by
  let f := fun v : Config I × PhasePoint => (v.1.1,v.2)
  have eq : admits E b = f '' unionBalls E b := by
    ext v
    constructor
    · rintro ⟨z,k⟩
      exact ⟨((v.1,z),v.2),k,rfl⟩
    rintro ⟨⟨⟨p,z⟩,y⟩,k,rfl⟩
    exact ⟨z,k⟩
  rw [eq]
  exact (union_compact h b).image (continuous_fst.fst.prodMk continuous_snd)

def integrand (E : Set (Config I × PhasePoint)) (b : ℝ)
    (g : (I → RoughPin) × PhasePoint → ℝ≥0∞) :=
  (unionBalls E b).indicator (fun v => g (v.1.1,v.2))

def average (E : Set (Config I × PhasePoint)) (b : ℝ)
    (g : (I → RoughPin) × PhasePoint → ℝ≥0∞) (q : Config I) :=
  (area b)⁻¹ * ∫⁻ y, integrand E b g (q,y)

lemma integrand_m [Fintype I] (h : IsCompact E) (mg : Measurable g) (b : ℝ) :
    Measurable (integrand E b g) :=
  (mg.comp (measurable_fst.fst.prodMk measurable_snd)).indicator (union_compact h b).measurableSet

lemma average_m [Fintype I] (h : IsCompact E) (mg : Measurable g) (b : ℝ) : Measurable (average E b g) :=
  measurable_const.mul (integrand_m h mg b).lintegral_prod_right'

lemma dominate (bp : 0 < b) (live : (q,z) ∈ E)
    (pay : ∀ y, ‖y-z‖ ≤ b → v₀ ≤ g (q.1,y)) :
    v₀ ≤ average E b g q := by
  refine part_average (z:=z) bp ?_
  intro y hy
  have member : (q,y) ∈ unionBalls E b := ⟨z,live,hy⟩
  dsimp only [integrand]
  rw [indicator_of_mem member]
  exact pay y hy

end
end CoulombR12.AnchorVolume
