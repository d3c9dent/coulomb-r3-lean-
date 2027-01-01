import CoulombR12.MeasuredChord.Payment
import CoulombR3.Section3.ResidenceTheorem

/-! R12 l:pairkernel. Arbitrary witness constants and all enlarged radii on the original interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords
open TwoChords.Residence (Test Shell equivalent base thin thick reserve shellC)
open TreeVolume (actual)
open CoulombR3.Section4.Marginal (Free)
open Restoration (R Rp)
open VelocityTest (name)
open Residence (same_at)
open Fan (absorb)
variable {n : ℕ} {a M D Z σ η χ μ β s t p q K E Y₀ C H N δ u r V W : ℝ}
    {P : GroupSystem n} {i j l : Fin n} {e f g : LocalEdge P}
    {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {cal : Calibration F.base} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n} {w₀ : Monitor.Targets}
    {X Y : ℝ → PhasePoint} {S : Set (Fin n)} {o : Option (LocalEdge P)}

/-- Only the interval endpoints of the clock enter the occupation estimate. -/
def Close (a : ℝ) (P : GroupSystem n) (i : Fin n) (X : ℝ → PhasePoint)
    (E : ℝ) := ∀ t ∈ Icc (-a) P.t₁, ‖X t - actual P i t‖ ≤ E

def price (C K : ℝ) := 4*(20+4*C)*(1+2*K)

lemma kp (cp : 0 < C) (k : 1 ≤ K) : 0 < price C K := by
  unfold price; positivity

theorem occupation (F : FlowData a σ) (h : Shell P C) (cp : 0 < C)
    (ij : i ≠ j) (k : 1 ≤ K) (pq : 0 < q)
    (lo : ∀ t ∈ Icc 0 P.t₁, q ≤ P.qScale i j t)
    (eq : equivalent P i j) (st : 0 ≤ P.t₁)
    (hx : Close a P i X (K*E)) (hy : Close a P j Y (K*E))
    (s₀ : s ≤ P.t₁) (cx : ContinuousOn X (Icc (-a) s))
    (cy : ContinuousOn Y (Icc (-a) s)) (hb : 0 < u) (hd : 0 < δ) (d : E ≤ δ) :
    TwoChords.peak (Icc (-a) s) u δ X Y ≤ ENNReal.ofReal (price C K / (u*q)) := by
  have eq₀ : price C K/(u*q) = 4*((20+4*C)*(1+2*K)/q)/u := by unfold price; ring
  rw [eq₀]
  refine Residence.kernel hb (by positivity) hd isClosed_Icc cx cy ?_
  intro p pd
  have pp := hd.trans_le pd
  refine (measure_mono ?_).trans ((Residence.residence (Monitor.clock F) h cp ij pq lo eq st
    ((1+2*K)*p) (by positivity)).trans_eq (by congr 1;ring))
  rintro t ⟨ht,m⟩
  have ht' : t ∈ Icc (-a) P.t₁ := ⟨ht.1,ht.2.trans s₀⟩
  have v := (Residence.near.pair (B:=Monitor.clock F) (P:=P) (i:=i) (j:=j)
    (X:=X) (Y:=Y) (E:=K*E) hx hy ht').1
  refine ⟨ht',v.trans ?_⟩
  linarith only [m,mul_le_mul_of_nonneg_left (d.trans pd) (zero_le_one.trans k)]

end
end CoulombR12.PairKernel
