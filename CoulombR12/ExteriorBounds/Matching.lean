import CoulombR12.ExteriorBounds.Mask
import CoulombR12.Centres.Diagonal

/-! The union of the original marks with the angular matching is a matching. The estimate uses the original angular threshold and the initial-scale floor. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {u : LocalEdge P} {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}

def Thresh (D : Calibration B) (w : Coordinates.Range) (A : Settings) (N : ℝ) :=
  N^(-w.p.chi) ≤ (A.A*Real.log N)⁻¹*D.lower

theorem eventually_thresh (D : Calibration B) (w : Coordinates.Range) (A : Settings) :
    ∀ᶠ n : ℕ in atTop, Thresh D w A n :=
  tendsto_natCast_atTop_atTop.eventually (D.threshold A.ap w.p)

theorem large (x : Dates.Ready D A w.p Λ d M P) (tol : A.ε = D.tol)
    (t : Thresh D w A n) (small : A.ψ < 1/1000)
    (g : e₁ ∈ Marks.matching D P w.p) :
    P.N^(100*A.ψ) < Marks.weight e₁ B.T A.Tbar A.A := by
  obtain ⟨iso,ang⟩ := (show Mixed.Inputs.flagged e₁ D w.p from g)
  rw [← tol] at iso
  rw [← x.size] at t
  have v := D.lower_bound A.ap A.tp x.setup.n₃ e₁ (x.cert _ iso)
  have w₀ := local_angle_weight P.hN (x.setup.pos e₁).le ang t
    ((Real.rpow_nonneg P.hN.le _).trans ang) v
  refine lt_of_lt_of_le ?_ w₀
  have h := pow_le_pow_left₀ (Real.rpow_nonneg P.hN.le _) (x.floor e₁) 2
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg P.hN.le _))
  rw [← Real.rpow_mul_natCast P.hN.le,← Real.rpow_add P.hN]
  apply Real.rpow_lt_rpow_of_exponent_lt (by linarith [x.setup.n₃])
  have y := w.p.chi_le_ten_neg4
  norm_num at y ⊢
  linarith

lemma flip (m : e₁.Adj e₂) : e₂.Adj e₁ := by
  rcases m with ⟨z,t⟩
  exact ⟨z.symm,by grind⟩

theorem matching (x : Dates.Ready D A w.p Λ d M P) (tol : A.ε = D.tol)
    (t : Thresh D w A n) (small : A.ψ < 1/1000) (one : Pruning.IsSingle B A P) :
    IsMatching LocalEdge.Adj {e : LocalEdge P | Marks.marked B A.ψ e ∨ e ∈ Marks.matching D P w.p} := by
  have disj (u v : LocalEdge P) (m : Marks.marked B A.ψ u)
      (h : v ∈ Marks.matching D P w.p) (q : u.Adj v) : False :=
    (large x tol t small h).not_ge ((x.test.marked_bound m).2 _ q)
  rintro u (m|m) v (h|h) q
  · exact one u m v q h
  · exact disj u v m h q
  · exact disj v u h m (flip q)
  · exact x.prepared.actual.matching _ m _ h q

lemma single (x : Response.Sample F w cal A Λ β d M ε D₀ Z H hn hc) :
    Pruning.IsSingle F.base A P := by
  obtain ⟨_,_,entry,h⟩ := x.actual
  exact Pruning.single (entry.clear P P.t₁ h.orbit).launch

end
end CoulombR12.ExteriorBounds
