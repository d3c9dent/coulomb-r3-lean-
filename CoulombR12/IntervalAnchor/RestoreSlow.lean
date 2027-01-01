import CoulombR3.Section3.RestoreSlow
import CoulombR12.Convergence.Background

/-! Generalization of the indicated arguments of CoulombR3.Section3.RestoreSlow to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}
open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : CoulombR12.IntervalBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size
variable {i₀ j₀ l : Fin n} {s t₀ u : ℝ}

def fieldAtOnInterval (B : CoulombR12.IntervalBackground) (P : GroupSystem n) (i : Fin n) (u : ℝ) :=
  B.E u (P.x i u)

lemma fcOnInterval (h : Physical P) (f : P.t₁ ≤ B.T) (i : Fin n) :
    ContinuousOn (fieldAtOnInterval B P i) (Icc 0 P.t₁) :=
  B.hE_cont.comp (continuousOn_id.prodMk (one_x h i))
    (fun _ h => ⟨⟨h.1,h.2.trans f⟩,trivial⟩)

end
end CoulombR3.Section3.Restoration
