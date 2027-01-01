import CoulombR12.SmoothDetails.Tree

/-! The signed phase error at all vertices of a bounded tree, under the original stopped-history estimates. With no internal bridge the extra term vanishes identically. -/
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

def bridge (n m : ℕ) (δ : ℝ) := if 0 < m then boxScaleP0 n δ else 0

theorem bridge_mem (nn : 1 ≤ (n:ℝ)) (sm : δ ≤ 1/100) :
    bridge n m δ ∈ Icc (0:ℝ) 1 := by
  unfold bridge
  split
  · have np := zero_lt_one.trans_le nn
    refine ⟨(boxScaleP0_pos np).le,?_⟩
    rw [boxScaleP0,←Real.rpow_add np]
    exact Real.rpow_le_one_of_one_le_of_nonpos nn (by linarith)
  exact ⟨le_rfl,zero_le_one⟩

theorem smooth (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (dl : w.δ' ≤ w.p.deltaStar) (k : ℕ) (lp : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop,
    ∀ {B : GroupSystem n} {w₀ : Targets} {D Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F w A D Z Λ w₀ hn hc x →
      Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
      Graph.Terminal w D Z n →
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (b : Frame V a T)
      (p : V → RoughPin) (σ : V → Fin n) (s M δ : ℝ) (m : ℕ),
      0 ≤ M → δ ≤ 1/100 →
      (∀ v j, σ v ≠ j → bulkWeight B T A.A (σ v) j ≤ 2*(n:ℝ)^M) →
      b.B = Window.canonical F.toDensity → (∀ v, b.g.force v = 0) →
      Primitive.Valid b B σ p (L*bridge n m δ) →
      s ∈ Icc (-a) B.t₁ → b.run p b.root s = Primitive.phase B (σ b.root) s →
    ∀ y, (Primitive.route b y).length ≤ k → ∀ t ∈ Icc (-a) B.t₁,
      dist (Primitive.phase B (σ y) t) (b.run p y t) ≤
        charge F w L k * min 1 ((n:ℝ)^(-(1/2:ℝ))*(n:ℝ)^(M/2+2*w.γ) +
          (if 0 < m then boxScaleP0 n δ else 0)) := by
  have gp := w.hβ.trans w.hβγ
  filter_upwards [Binned.bounded F w A dl,
    VelocityPath.bound F w A (by linarith : w.γ < 3*w.γ/2),
    ((tendsto_rpow_atTop gp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2]
    with n bounded ctrl lg B w₀ D Z Λ hn hc x tr start term V hv dec b p σ s M δ m mp sm
      light field free pin ht launch y depth t mem
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have u : Reading F w A B b p σ M w.γ L (bridge n m δ) s :=
    ⟨VelocityPath.physical tr,bounded tr start term,ctrl tr start dl term,hn,mp,gp.le,lg,light,
      bridge_mem nn sm,lp,field,free,pin,ht,launch⟩
  rw [←Real.rpow_add (zero_lt_one.trans_le nn),←add_assoc]
  exact tree u y depth mem

end
end CoulombR12.SmoothDetails
