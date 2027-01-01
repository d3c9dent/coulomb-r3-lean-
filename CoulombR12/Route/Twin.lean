import CoulombR12.Route.Both
import CoulombR12.Route.Single

/-! The signed two-branch estimate on an arbitrary section of the original tree. All remaining hard pins, including those which affect the root, are recomputed before applying it. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}
variable {M c A : ℝ≥0∞} {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)]
    {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {g : (V → RoughPin) → RoughVertexForces V (-a) T}
    {free : V → Prop} [DecidablePred free] {k : ℕ}

variable {B : RoughSpatialField} {N L K r₀ : ℝ}

open Returns
variable {P : Density T} {C : ℝ} {U : Set (RoughPin × RoughPin)}

def Twin (P : Density T) (a D R L K r₀ N : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ FreeCost P D R C ∧
    ∀ η, 0 ≤ η → η ≤ wide N → major L r₀ N * major L r₀ N *
      ENNReal.ofReal ((removed a T R+C)*η^(0.01:ℝ))*ENNReal.ofReal K^300 ≤ ENNReal.ofReal (gain N)

theorem twin_fit (P : Density T) (tp : 0 < T) (an : 0 ≤ a) (j : 0 < R) (dn : 0 ≤ D)
    (ln : 0 ≤ L) (kn : 0 ≤ K) (r₀ : ℝ) :
    ∀ᶠ N : ℝ in atTop, Twin P a D R L K r₀ N := by
  obtain ⟨C,cp,h⟩ := Fork.pins P tp dn j
  have r := removed_nn ((neg_nonpos.mpr an).trans tp.le) R
  filter_upwards [both ln (add_nonneg r cp.le) kn r₀] with N b
  exact ⟨C,cp,h,b⟩

namespace Frame
variable (d : Frame V a T)

def Dual (P : Density T) (p : V → RoughPin) (v w i j : V) (R D η : ℝ) :=
  valid a T R (p i) ∧ valid a T R (p j) ∧
  Permit (η^(0.01:ℝ)) (p i) ∧ Permit (η^(0.01:ℝ)) (p j) ∧
  d.g.force i = 0 ∧ d.g.force j = 0 ∧
  P.M*T+(d.impulse v).cost ≤ D ∧ P.M*T+(d.impulse w).cost ≤ D ∧
  d.Bound p v D ∧ d.Bound p w D ∧ d.Meet p i j D η

lemma input (b : d.Split v w i j) (p : V → RoughPin)
    (h : d.Dual P (replace i j p e) v w i j R D η) : d.Input P v w i j p e R D η := by
  unfold Dual at h
  rw [left,right (d.different b)] at h
  obtain ⟨a₁,a₂,b₁,b₂,c₁,c₂,k₁,k₂,l₁,l₂,m⟩ := h
  exact ⟨a₁,a₂,b₁,b₂,c₁,c₂,k₁,k₂,l₁,l₂,m⟩

theorem twin (f : d.B = Window.canonical P) (j₀ : 0 < R) (b : 1 ≤ K) (nN : 1 ≤ N)
    (F : Twin P a D R L K r₀ N)
    (ep : 0 < η) (es : η ≤ wide N) (et : η ≤ T)
    (hi : free i) (hj : free j) (size : Fintype.card (Subtype free) ≤ 300)
    (a₀ : ∀ x, ν x univ ≤ ENNReal.ofReal K)
    (split : d.Split v w i j)
    (l : ν i ≤ major L r₀ N • FreePin.ref a T R m)
    (r : ν j ≤ major L r₀ N • FreePin.ref a T R n)
    (st : stable g i j) (me : MeasurableSet E)
    (h : ∀ p ∈ E, (d.change (g p)).Dual P p v w i j R D η)
    (fixed : {x // ¬ free x} → RoughPin) :
    Measure.pi (fun x : Subtype free => ν x.val) (roughPinSection free fixed E) ≤
      ENNReal.ofReal (gain N) := by
  obtain ⟨C,cp,c,pay⟩ := F
  have u : η ≤ 1 := es.trans (Real.rpow_le_one_of_one_le_of_nonpos nN (by norm_num))
  have := ref_finite j₀ a T m
  have := ref_finite j₀ a T n
  refine (section_pair hi hj (d.different split) me (one_le_ofReal b) a₀ size ?_ fixed).trans
    (pay η ep.le es)
  intro q
  have k : (d.change (g q)).Split v w i j := ⟨split.left,split.right,split.lr,split.rl⟩
  refine (dominated l r _).trans (mul_le_mul_right
    ((d.change (g q)).two_pins f j₀ k q ep u et cp c (restricted i j q me) ?_) _)
  intro e he
  apply (d.change (g q)).input k
  have z := h (replace i j q e) he
  rwa [st] at z

end Frame

end
end CoulombR12.Route
