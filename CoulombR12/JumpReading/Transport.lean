import CoulombR12.JumpReading.Clue

/-! Conversion from a physical common pin to Kepler volume coordinates and dyadic scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpReading
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}
open CoreEstimate (Journey drift Input price speedCost heightCost)
open MarkPins (child Forecast enlarged)
open Returns hiding pre
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)} {J J₁ : Set PhasePoint}
    {R₁ R₂ R₃ ρ τ ψ ξ σ : ℝ} {x y : PhasePoint} {cal₀ : Calibration F.base}
    {d : Input cal₀ f β C₇ s H G} {m : Journey F cal₀ f C₇ β G s b t K}

open KeplerVolume (clock output)
open Marks (wide)
open TreeVolume (pre scale)
open PinDensity (scaleP)
variable {Y : RoughPin}

lemma to_transport (time : Y.1 ∈ Icc (-A) T)
    (early : -(M*wide N ρ q/q) ≤ Y.1)
    (k : Clue F J (max Y.1 0) N q (p*N^τ) (wide N ρ q) C x (pre Y).2) :
    PinDensity.transport F J A C M N p q ρ τ (x,Y) := by
  have eq : clock T Y.1 = max Y.1 0 := min_eq_right (max_le time.2 (Initial.ends F))
  have eq' : clock T (max Y.1 0) = clock T Y.1 := by simp [clock]
  obtain ⟨b,L,in₁,s,e,v,r,u,w⟩ := k
  have duration : PinDensity.duration T (radius N q/q) b (max Y.1 0) =
      PinDensity.duration T (radius N q/q) b Y.1 := by simp only [PinDensity.duration,eq']
  rw [duration] at e r u w
  refine ⟨b,?_⟩
  unfold KeplerVolume.Admits
  dsimp only
  rw [eq]
  refine ⟨L,in₁,s,e,v,r,?_⟩
  let t := max Y.1 0+PinDensity.duration T (radius N q/q) b Y.1
  have j : output F (x,Y) (L.v t) =
      (source F (max Y.1 0) x (pre Y).2 (L.v t),Y.1,L.v t) := by
    simp only [output,eq,source,pre]
  change JumpPin.Launch F J (wide N ρ q) q C M A (output F (x,Y) (L.v t))
  rw [j]
  exact ⟨w.parent,time,early,u,fun _ => w⟩

lemma dyadic (np : 0 < N) (qp : 0 < q) (hp : 0 < h)
    (x : Q ∈ Icc q (2*q)) (y : R ∈ Icc h (2*h)) :
    scaleP N q h / 2 ≤ radius N Q / Real.sqrt R ∧
      radius N Q / Real.sqrt R ≤ scaleP N q h := by
  have a := qp.trans_le x.1
  have b := hp.trans_le y.1
  have d := PinDensity.scale_pos np qp hp
  have v := div_pos (Marks.radius_pos np a) (Real.sqrt_pos.mpr b)
  have d₁ : scaleP N q h ^ 2 = (N*q*h)⁻¹ := by
    rw [scaleP,div_pow,radius_sq np qp,Real.sq_sqrt hp.le,div_eq_mul_inv,←mul_inv]
  have d₂ : (radius N Q / Real.sqrt R)^2 = (N*Q*R)⁻¹ := by
    rw [div_pow,radius_sq np a,Real.sq_sqrt b.le,div_eq_mul_inv,←mul_inv]
  constructor
  · apply le_of_sq_le_sq _ v.le
    rw [d₂,div_pow,d₁,div_eq_mul_inv,←mul_inv]
    apply inv_anti₀ (by positivity)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left x.2 np.le) y.2 b.le
      (by positivity)).trans_eq (by ring)
  apply le_of_sq_le_sq _ d.le
  rw [d₁,d₂]
  exact inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left x.1 np.le)
    y.1 hp.le (by positivity))

end
end CoulombR12.JumpReading
