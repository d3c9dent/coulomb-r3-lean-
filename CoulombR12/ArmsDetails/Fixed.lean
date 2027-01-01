import CoulombR12.ArmsDetails.Cycle
import CoulombR12.PairKernel.Theorem

/-! Apply the estimate for the actual two distinct trajectories at the contracted edge, on a common completion prefix. The dyadic bin implies Q ≤ 2. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ArmsDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open ShortTwo (Short Preserves)
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q u v : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {p' q' t' : ℝ} {L₀ : ℝ≥0∞}
    {m σ τ ξ δ β γ μ : ℝ} {E : Set PhasePoint} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)

variable (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (cp : 0 < C) (bp : 0 < b) (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 1)
    (mx : Measurable X) (my : Measurable Y) (mz : Measurable Z)
variable {f : Tests} (obs : Pair B L J C p q p' q' σ Z f)
    (rg : Ranges p q p' q') (rad : Radius b R p q p' q' r σ δ γ)

open Section2.Particles Diagonal Orbit
open Passages
open PairKernel (Admit Conclusion)
open Residence (thin thick)
variable {n : ℕ} {P : GroupSystem n} {i j : Fin n} {S : Set (Fin n)} {e : LocalEdge P}
    {B₁ : VlasovBackground} {G : Graph.Settings} {U : ℝ}

include vol localJ mj sub cp mx mz obs rg in
theorem fixed (d : Radius (thin μ P.N) (thick μ P.N) p q p' q' r σ δ γ)
    (test : Conclusion a B₁ G P u μ K S (some e))
    (name : VelocityTest.name e = s(i,j)) (low : e.initialScale ≤ Q) (high : Q ≤ 2*e.initialScale)
    (left : Admit a P u μ i X) (right : Admit a P u μ j Z)
    (speed : 0 < Q) (pre : J ⊆ Icc (-a) s) (st : s ≤ P.t₁) (l : List Edge) :
    chain B L J C (last J f) l X ≤
      (step C J ^ l.length * price C 1 * ENNReal.ofReal (max 2 K)) *
        ENNReal.ofReal γ * ENNReal.ofReal (1/(thin μ P.N*Q)) := by
  have t := test.fixed rfl name low high left right
  have qu := high.trans (by nlinarith only [show e.initialScale ≤ 1 from min_le_left ..] :
    2*e.initialScale ≤ 2)
  have cap := (peak_mono pre).trans (t.2 s st δ d.lo)
  rw [show K/Q/thin μ P.N = K/(thin μ P.N*Q) by ring] at cap
  exact through vol localJ mj sub cp (PairKernel.thin_pos P.hN _) mx mz obs rg d speed qu
    cap l

end
end CoulombR12.ArmsDetails
