import CoulombR12.JumpReading.Transport

/-! A dated reading retains both lower density bounds after undoing the shear. -/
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

open TreeVolume (scale pre)
open Marks (wide)
open PinDensity (scaleP)
variable {Y : RoughPin} {A₁ : Graph.Settings}

lemma scale_eq (y₀ : y = history P s e.right-history P s e.left) :
    ‖y.1‖ = P.r e.left e.right s ∧ scale P.N y = P.qScale e.left e.right s := by
  subst y
  simp only [scale,FreePin.q,GroupSystem.r,GroupSystem.vRel,GroupSystem.qScale,
    Prod.fst_sub,Prod.snd_sub]
  change ‖P.x e.right s-P.x e.left s‖ = _ ∧ min (1:ℝ)
    (‖P.x e.right s-P.x e.left s‖ + ‖P.v e.right s-P.v e.left s‖ + (Real.sqrt (P.N*‖P.x e.right s-P.x e.left s‖))⁻¹) = _
  rw [norm_sub_rev (P.x e.right s),norm_sub_rev (P.v e.right s)]
  exact ⟨rfl,rfl⟩

lemma record (d : Input cal₀ f β C₇ (max Y.1 0) H G)
    (time : Y.1 ∈ Icc (-A₁.Tbar) T)
    (early : -(M*wide P.N ρ q/q) ≤ Y.1) (qp : 0 < q) (hp : 0 < h)
    (speed : f.Q ∈ Icc q (2*q)) (height : f.Dscale ∈ Icc h (2*h))
    (small : P.N^(-(1/3:ℝ)) ≤ f.Q) (big : P.N^ξ ≤ f.Dscale)
    (y₀ : (pre Y).2 = history P (max Y.1 0) e.right-history P (max Y.1 0) e.left)
    (k : Clue F J (max Y.1 0) P.N q (scaleP P.N q h * P.N^τ) (wide P.N ρ q) C x (pre Y).2) :
    PinDensity.Reading F cal₀ A₁ C M τ ξ ρ J P.N q h (x,Y) := by
  have l := dyadic P.hN qp hp speed height
  rw [←f.relations.1] at l
  have u := scale_eq y₀
  refine ⟨speed.1.trans f.hQ1,small.trans speed.2,big.trans height.2,
    (l.1.trans (f.minimum _ d.date)).trans_eq u.1.symm,?_,to_transport time early k⟩
  have c := (f.hq _ d.date).1
  rw [d.ratio] at c
  exact ((div_le_div_of_nonneg_right speed.1 (zero_le_one.trans cal₀.cq)).trans c).trans_eq u.2.symm

end
end CoulombR12.JumpReading
