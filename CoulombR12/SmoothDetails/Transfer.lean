import CoulombR12.SmoothDetails.Flow

/-! A reading consists of a measured root, unforced comparison tree and the incident weight bounds. Transfer comparison estimates across two arbitrary dates. -/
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

structure Reading (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (B : GroupSystem n) (b : Frame V a T) (p : V → RoughPin) (σ : V → Fin n)
    (M γ L D s : ℝ) : Prop where
  act : Restore.Actual F.base B
  bd : Binned.Bound F w A B
  ctrl : Controlled F w A (3*γ) B
  count : 3 ≤ n
  mp : 0 ≤ M
  gp : 0 ≤ γ
  large : 2 ≤ (n:ℝ)^γ
  small : ∀ v j, σ v ≠ j → bulkWeight B T A.A (σ v) j ≤ 2*(n:ℝ)^M
  dn : D ∈ Icc 0 1
  lp : 0 ≤ L
  field : b.B = Window.canonical F.toDensity
  free : ∀ v, b.g.force v = 0
  pins : Primitive.Valid b B σ p (L*D)
  launch : s ∈ Icc (-a) B.t₁
  root : b.run p b.root s = Primitive.phase B (σ b.root) s

def next (F : FlowData a T) (w : Coordinates.Range) (L C : ℝ) :=
  loss F w + factor F * (factor F * (loss F w + (C+L)))

variable (r₀ : Reading F w A B b p σ M γ L D s)

theorem factor_pos (F : FlowData a T) : 0 < factor F :=
  mul_pos two_pos (growth_pos _)

include r₀ in
theorem moved (h : t ∈ Icc (-a) B.t₁) (v : V) :
    dist (Primitive.phase B (σ v) t) (signed F t (history B 0 (σ v))) ≤
      loss F w * size n M γ D :=
  single r₀.act r₀.bd r₀.ctrl r₀.count r₀.mp r₀.gp r₀.large (r₀.small v) r₀.dn.1 h

include r₀ in
lemma transfer (u : r ∈ Icc (-a) B.t₁) (h : t ∈ Icc (-a) B.t₁)
    (err : dist (Primitive.phase B (σ v) r) (b.run p v r) ≤ (C+L)*size n M γ D) :
    dist (Primitive.phase B (σ v) t) (b.run p v t) ≤ next F w L C * size n M γ D := by
  obtain ⟨g,_,a₀⟩ := times r₀.act u
  obtain ⟨j,_,b₀⟩ := times r₀.act h
  rw [flows r₀.field r₀.free ⟨u.1,u.2.trans r₀.act.stop⟩] at err
  rw [flows r₀.field r₀.free ⟨h.1,h.2.trans r₀.act.stop⟩]
  have fp := (factor_pos F).le
  unfold next
  rw [add_mul,mul_assoc,mul_assoc,add_mul]
  refine (dist_triangle _ (signed F t (history B 0 (σ v))) _).trans
    (add_le_add (moved r₀ h v) ((upper j b₀ _ _).trans (mul_le_mul_of_nonneg_left
      ((inverse g a₀ _ _).trans (mul_le_mul_of_nonneg_left ?_ fp)) fp)))
  refine (dist_triangle _ (Primitive.phase B (σ v) r) _).trans (add_le_add ?_ err)
  rw [dist_comm]
  exact moved r₀ u v

end
end CoulombR12.SmoothDetails
