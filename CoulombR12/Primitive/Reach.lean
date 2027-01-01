import CoulombR12.Primitive.Record

/-! Uniform accuracy on the entire signed physical prefix with explicit dependence on the depth and the total path variation. -/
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
open PinMoment
variable {Y₀ : ℝ} {k : ℕ} (eq : b.B = Window.canonical F.toDensity)
variable (w : Play l B F u₀ b σ p C D t) (acc : Accurate l F r₁ u₀ B)
    (tr : Tracks b p M R) (dn : 0 ≤ D)

def budget (l : Level) (F : FlowData a T) (r₁ : Coordinates.Range)
    (M R D N : ℝ) :=
  Real.exp ((1+F.C)*(M+2)) * (2*(R+1)*cost l r₁ N+R*(4*D))

include h acc tr dn in
theorem reach (y : V) (hs : s ∈ Icc 0 B.t₁) :
    err w y s ≤ budget l F r₁ M R D n := by
  let W := route b y
  let q := clock b p y
  let f := fun i => err w (W.getVert i)
  have j (k) (m : k < W.length) := Play.transfer h w (step (b:=b) (y:=y) m)
  have start : f 0 (pin t) = 0 := by
    unfold f
    rw [W.getVert_zero]
    exact Play.zero h w
  obtain ⟨size,bound⟩ := tr y
  have mn : 0 ≤ M := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans bound
  have v := spread (k:=W.length) (add_nonneg zero_le_one F.pos : 0 ≤ 1+F.C) f q
    (by positivity : 0 ≤ 4*D) (cost_nn l r₁) mn (h.orbit.2.1.trans F.hT)
    (show pin t ∈ Icc 0 B.t₁ from ⟨le_max_right ..,max_le w.time.2 h.pos.le⟩) hs
    (fun k m => (j k m).1) bound start
    (fun i _ _ => delta_nn (leg w.field p (W.getVert i)))
    (fun i _ hr _ ht => advance h (leg w.field p (W.getVert i)) acc (w.signal _) hr ht)
    (fun k m => (j k m).2)
  unfold f at v
  rw [W.getVert_length] at v
  have nn := cost_nn (n:=n) l r₁
  apply v.trans
  unfold budget
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left size _) (by norm_num)) nn)
    (mul_le_mul_of_nonneg_right size (by positivity))) (Real.exp_pos _).le

include h acc tr dn w in
theorem whole (y : V) (hs : s ∈ Icc (-a) B.t₁) :
    ‖(phase B (σ y) s).1-(b.run p y s).1‖ + ‖(phase B (σ y) s).2-(b.run p y s).2‖ ≤
      2*budget l F r₁ M R D n := by
  have u := reach h w acc tr dn y
    (show pin s ∈ Icc 0 B.t₁ from ⟨le_max_right ..,max_le hs.2 h.pos.le⟩)
  exact (signed (leg w.field p y) (w.signal y)
    (show s ∈ Icc (-a) T from ⟨hs.1,hs.2.trans h.orbit.2.1⟩)).trans
    (mul_le_mul_of_nonneg_left u (by norm_num))

include h acc tr dn w in
theorem comparison (y : V) (hs : s ∈ Icc 0 B.t₁) :
    dist (b.run p y s) (history B s (σ y)) ≤ budget l F r₁ M R D n := by
  rw [_root_.dist_comm,dist_eq_norm,Prod.norm_def]
  exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (reach h w acc tr dn y hs)

end
end CoulombR12.Primitive
