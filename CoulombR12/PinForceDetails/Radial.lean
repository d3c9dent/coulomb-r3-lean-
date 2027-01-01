import CoulombR12.PinForceDetails.Central

/-! Exact half-line radial integral, including the height identity. The force vanishes outside the connected component of the safe set containing the pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinForceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles Graph
open Passages.Individual (Isolated)
open CoulombR3.Section2.Background
open RetainedForce (keep safe force)
open Asymptotics
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n l : ℕ} {a T t p q c Q M G D C N d H K₀ δ ε s : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {cal : Calibration B} {A : Graph.Settings} {Λ : Finset ℝ} {e : LocalEdge P}
    {f : Profile P e.left e.right} {K : KeplerSolution}

theorem integral (pp : 0 < p) (qp : 0 < Q) :
    (∫ t : ℝ in Ioi 0, 1/(p+Q*t)^2) = 1/(p*Q) := by
  let g := fun t : ℝ => -(1/(p+Q*t))/Q
  have df : ∀ t ∈ Ici 0, HasDerivAt g (1/(p+Q*t)^2) t := by
    intro t ht
    have e : 0 < p+Q*t := add_pos_of_pos_of_nonneg pp (mul_nonneg qp.le ht)
    have d := (((hasDerivAt_id' t).const_mul Q).const_add p).inv e.ne'
    simp only [one_div,g]
    exact (d.neg.div_const Q).congr_deriv (by field_simp)
  have v : Tendsto (fun t : ℝ => p + Q*t) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left pp.le) (tendsto_id.const_mul_atTop qp)
  have z : Tendsto g atTop (𝓝 0) := by
    simpa only [g,neg_zero,zero_div] using
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop v).neg.div_const Q
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' df (fun _ _ => by positivity) z]
  dsimp only [g]
  rw [mul_zero,add_zero]
  ring

theorem impulse (f : Profile P e.left e.right) (C : ℝ) :
    C / P.N * (∫ s : ℝ in Ioi 0, 1/(f.p+f.Q*s)^2) = C / (P.N*f.p*f.Q) ∧
    C / (P.N*f.p*f.Q) = C * f.Q * Real.sqrt (f.Dscale / effective P.N f.Q) := by
  rw [integral f.p_pos f.hQ,←f.relations.2.2,pulseTheta]
  have a := f.hQ
  have b := f.p_pos
  have y := P.hN
  constructor <;> field_simp

theorem component (g : t ∈ keep K s c p q) :
    uIcc s t ⊆ safe K s c p q ∧ c*(p+q*|t-s|) ≤ ‖K.z t‖ ∧
    force K s c p q t = K.N⁻¹ • coulombK (K.z t) :=
  ⟨RetainedForce.seg.mp g,(RetainedForce.kept g).2,RetainedForce.at_date g⟩

theorem zero_off (o : t ∉ keep K s c p q) : force K s c p q t = 0 := indicator_of_notMem o _

end
end CoulombR12.PinForceDetails
