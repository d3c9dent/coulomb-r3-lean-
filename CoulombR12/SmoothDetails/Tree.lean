import CoulombR12.SmoothDetails.Transfer

/-! Propagation through the actual edge translations along the unique rooted tree path, without any ordering of the pin dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SmoothDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Background
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional
open TreeVolume (spanR boundsR)
open PinMoment (pin)
open Restoration (castPin segment)
open VelocityPath (Smooth errorFee fee_pos Controlled)
open Route (Frame)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T C D Z d M L α β ε s r t χ δ ρ γ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {V : Type u} [Fintype V] [DecidableEq V] {b : Frame V a T} {p : V → RoughPin}
    {σ : V → Fin n} {v y : V} {z z' : PhasePoint}

def charge (F : FlowData a T) (w : Coordinates.Range) (L : ℝ) : ℕ → ℝ
  | 0 => next F w L 0
  | k+1 => max (charge F w L k) (next F w L (charge F w L k))

lemma monotone (F : FlowData a T) (w : Coordinates.Range) (L : ℝ) :
    Monotone (charge F w L) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [charge]
  exact le_max_left ..

lemma size_nn (dn : 0 ≤ D) : 0 ≤ size n M γ D :=
  le_min zero_le_one (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) dn)

variable (r₀ : Reading F w A B b p σ M γ L D s)
include r₀

lemma anchor (u : t ∈ Icc (-a) B.t₁) :
    dist (Primitive.phase B (σ b.root) t) (b.run p b.root t) ≤
      charge F w L 0 * size n M γ D := by
  rw [charge]
  apply transfer r₀ r₀.launch u
  rw [r₀.root,dist_self,zero_add]
  exact mul_nonneg r₀.lp (size_nn r₀.dn.1)

lemma jump (e : b.edge v y) (er : ∀ t ∈ Icc (-a) B.t₁,
    dist (Primitive.phase B (σ v) t) (b.run p v t) ≤ C * size n M γ D) :
    ∀ t ∈ Icc (-a) B.t₁, dist (Primitive.phase B (σ y) t) (b.run p y t) ≤
      next F w L C * size n M γ D := by
  intro t ht
  obtain ⟨u,d⟩ := r₀.pins v y e
  apply transfer r₀ u ht
  have g := Primitive.flight (p:=p) e (show (p y).1 ∈ Icc (-a) T from ⟨u.1,u.2.trans r₀.act.stop⟩)
  have l : D ≤ size n M γ D :=
    le_min r₀.dn.2 (le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have z := er _ u
  rw [dist_comm,dist_eq_norm] at z ⊢
  rw [Restoration.segment,TreeVolume.Kick.cast_sub,←g] at d
  have q (a b x y : PhasePoint) : b-y = (a-x)+((b-a)-(y-x)) := by abel
  rw [q (b.run p v (p y).1) _ (Primitive.phase B (σ v) (p y).1),add_mul]
  exact (norm_add_le ..).trans (add_le_add z (d.trans (mul_le_mul_of_nonneg_left l r₀.lp)))

theorem walk (h : k ≤ (Primitive.route b y).length) :
    let v := (Primitive.route b y).getVert k
    ∀ t ∈ Icc (-a) B.t₁, dist (Primitive.phase B (σ v) t) (b.run p v t) ≤
      charge F w L k * size n M γ D := by
  induction k with
  | zero =>
    simp only [SimpleGraph.Walk.getVert_zero]
    exact fun _ ht => anchor r₀ ht
  | succ k ih =>
    intro v t ht
    refine (jump r₀ (Primitive.step (b:=b) (y:=y) (by exact h : k < _))
      (ih (Nat.le_of_succ_le h)) t ht).trans ?_
    simp only [charge]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (size_nn r₀.dn.1)

theorem tree (y : V) (h : (Primitive.route b y).length ≤ k)
    (ht : t ∈ Icc (-a) B.t₁) :
    dist (Primitive.phase B (σ y) t) (b.run p y t) ≤
      charge F w L k * size n M γ D := by
  have u := walk r₀ (y:=y) le_rfl t ht
  rw [SimpleGraph.Walk.getVert_length] at u
  exact u.trans (mul_le_mul_of_nonneg_right (monotone F w L h) (size_nn r₀.dn.1))

end
end CoulombR12.SmoothDetails
