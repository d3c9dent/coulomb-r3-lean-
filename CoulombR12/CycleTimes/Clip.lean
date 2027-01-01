import CoulombR12.CycleTimes.Cyclic

/-! Identification of the physical clipped multiplier on heavy cycles. It is set to one off this set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
open scoped Interval RealInnerProductSpace
open Passages Marks Graph Angles Individual Dates Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open Moments (clock spread spread_pos quart)
variable {n g k R : ℕ} {N D Z d a t b c α β ψ ε ν L K M γ C δ : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {G : SimpleGraph (Fin n)} {i : Sym2 (Fin n)}

attribute [local irreducible] Sync.size
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Reduction.Blocks

def factor (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (U : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) (t : ℝ) :=
  if e ∈ U then
    let w := Dates.mass B u (f e) / P.N^u.ζ
    if P.N^(-u.ψ/100) ≤ primary (f e) then
      min (1+|t-centre (f e)| / duration (f e)) w
    else w
  else 1

namespace Choice
variable (h : Span cal u p M P) (x : Choice B u p a b δ k f)
include x h

theorem cyclic_edge (he : i ∈ cyclic (above G (sums B u f P.t₁) (P.N^u.ζ))) :
    ¬marked B u.ψ (f i) ∧ Graph.total B u (f i) P.t₁ = Dates.mass B u (f i) ∧
      Isolated B (f i) u.ε := by
  have off := x.unmarked h he
  have t : 0 ≤ toll P.N (f i).initialScale u.κ u.a := by
    unfold toll; split; exact x.boost.1; exact x.boost.2
  have hn : 1 ≤ P.N := by linarith [h.setup.n₃]
  have w : P.N^u.ζ < Graph.total B u (f i) P.t₁ := (Lag.cyclic_info he).2
  have eq : Graph.total B u (f i) P.t₁ = Dates.mass B u (f i) := by
    rw [Graph.total,ite_eq_right off,raised] at w ⊢
    refine (le_antisymm (le_of_not_gt ?_) (retain ..)).trans (h.setup.real_end B u (f i))
    intro large
    exact w.not_ge ((boosted large).1.trans
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith [x.positive])))
  exact ⟨off,eq,h.localTests.large _ (((Real.rpow_le_rpow_of_exponent_le hn x.zeta).trans
    w.le).trans_eq eq)⟩

theorem caps (G : SimpleGraph (Fin n)) :
    Lag.Caps G (sums B u f P.t₁) (duration ∘ f) (centre ∘ f) (clock B u ∘ f)
      (P.N^u.ζ) (2*spread cal u*Real.log P.N^2) M (Lag.multiplier B u f) := by
  intro i hi t paid
  obtain ⟨high,v⟩ := Lag.costly (B:=B) (A:=u) (u:=f i) (C:=t) paid
  obtain ⟨off,_,iso⟩ := x.cyclic_edge h hi
  have r := h.setup
  have mon := (r.omega B u (f i)).mono P.t₁
  have q : edgeQ (f i) B.T u.Tbar u.A P.t₁ (1/2) ∈ Outer.decile B u (f i) :=
    ⟨mon (by norm_num),mon (by norm_num)⟩
  refine ⟨?_,v⟩
  simp only [Central,Function.comp_apply,clock,off,↓reduceIte]
  exact ⟨div_pos ((Marks.trace r.h0 (f i)).pos _ (Marks.trace r.h0 (f i)).first_mem)
    (r.pos _),h.lower _ iso,h.centre _ off iso high q⟩

theorem multiplier_eq (he : i ∈ cyclic (above G (sums B u f P.t₁) (P.N^u.ζ))) (t : ℝ) :
    (Lag.multiplier B u f).val i t =
      factor B u f (cyclic (above G (sums B u f P.t₁) (P.N^u.ζ))) i t := by
  have eq := (x.cyclic_edge h he).2.1
  have w : P.N^u.ζ < Graph.total B u (f i) P.t₁ := (Lag.cyclic_info he).2
  have b := Lag.limit_one w
  have m := Lag.radial_one h.setup (f i) t
  have z : 1 ≤ (if Lag.high P u (f i) then min (Lag.radial (f i) t) (Lag.limit B u (f i))
      else Lag.limit B u (f i)) := by
    by_cases y : Lag.high P u (f i)
    · rw [ite_eq_left y]; exact le_min m b
    rw [ite_eq_right y]
    exact b
  change Lag.clip B u (f i) t = _
  unfold Lag.clip factor
  rw [max_eq_right z,ite_eq_left he]
  simp only [Lag.limit,eq]
  rfl

end Choice

end
end CoulombR12.CycleTimes
