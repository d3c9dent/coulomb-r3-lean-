import CoulombR12.TwoDetails.Prefix
import CoulombR12.PairKernel.Occupation

/-! Prefix version of the physical occupation bound. Enlarge the radius by the common phase error and keep the kernel calculation on this prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TwoDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles TwoChords Lag
open TwoChords.Residence (base thin thick reserve equivalent)
open Asymptotics
open CoulombR12.Tree (μ₀ μ₁)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n : ℕ} {N a b ℓ x y u v τ ξ δ q r R L K C D E β ψ T p Q G M ε μ σ t s : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint}

open PairKernel (Close price)
open TreeVolume (actual)
open Residence (Shell)
variable {i j : Fin n}

theorem occupied (F : FlowData a σ) (h : Shell P C) (cp : 0 < C)
    (ij : i ≠ j) (k : 1 ≤ K) (pq : 0 < q)
    (lo : ∀ t ∈ Icc 0 s, q ≤ P.qScale i j t)
    (eq : equivalent P i j) (st : 0 ≤ s)
    (hx : Close a P i X (K*E)) (hy : Close a P j Y (K*E))
    (s₀ : s ≤ P.t₁) (cx : ContinuousOn X (Icc (-a) s))
    (cy : ContinuousOn Y (Icc (-a) s)) (hb : 0 < u) (hd : 0 < δ) (d : E ≤ δ) :
    TwoChords.peak (Icc (-a) s) u δ X Y ≤ ENNReal.ofReal (price C K / (u*q)) := by
  have eq₀ : price C K/(u*q) = 4*((20+4*C)*(1+2*K)/q)/u := by unfold PairKernel.price; ring
  rw [eq₀]
  refine Residence.kernel hb (by positivity) hd isClosed_Icc cx cy ?_
  intro p pd
  have pp := hd.trans_le pd
  refine (measure_mono ?_).trans ((prefix_time s₀ (Monitor.clock F) h cp ij pq lo eq st
    ((1+2*K)*p) (by positivity)).trans_eq (by congr 1;ring))
  rintro t ⟨ht,m⟩
  have ht' : t ∈ Icc (-a) P.t₁ := ⟨ht.1,ht.2.trans s₀⟩
  have v := (Residence.near.pair (B:=Monitor.clock F) (P:=P) (i:=i) (j:=j)
    (X:=X) (Y:=Y) (E:=K*E) hx hy ht').1
  refine ⟨ht,v.trans ?_⟩
  linarith only [m,mul_le_mul_of_nonneg_left (d.trans pd) (zero_le_one.trans k)]


end
end CoulombR12.TwoDetails
