import CoulombR12.IntervalDetails.Width
import CoulombR12.IntervalDetails.Tail

/-! Full-window numerator divided by the physical mass. The first term uses the squared relative width, the second the unmarked secondary height. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IntervalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles
open Passages.Individual (Isolated)
open IntervalEvent (Hit)
open IntervalTail (span Costs)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {n : ℕ} {a T C Z d M v L α β ε s r t y χ δ ρ N Q q x H ψ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {e f : LocalEdge B} {p : LocalTestParams} {s₁ s₂ : ℝ}
    {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p B.N)

variable (big : B.N^(-A.ψ/200) < (f.dStar A.Tbar).real univ)
  (adj : e.Adj f) (iso : Isolated F.base f A.ε)
  (off : ¬Marks.marked F.base A.ψ f) (read : Dates.Reading F.base A w f J d M t)

def first {Y : VlasovBackground} (b : Calibration Y) (A : Graph.Settings) :=
  (b.c ^ 3)⁻¹ * A.A / b.lower

lemma first_pos {Y : VlasovBackground} (b : Calibration Y) (A : Graph.Settings) :
    0 < first b A := by unfold first; positivity [b.cp,b.lp,A.ap]

include reg cost big off iso in
lemma residue :
    secondary f (cell F.base.T F.base.L0) / Dates.mass F.base A f ≤ B.N^(-3*A.ψ/200) := by
  have np := B.hN
  rw [div_le_iff₀ (nonzero reg cost big)]
  refine (reg.facts f off iso).cap.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mass reg cost big) (by positivity)))
  rw [←Real.rpow_add np]
  exact le_of_eq (by ring_nf)

include reg hit cost big adj iso off read in
theorem isolated (fee : coefficient cal A * Real.log B.N ≤ B.N^(A.ψ/200))
    (u : d ≤ p.nu) (loc : |s-centre e| ≤ span n p) (sep : 5*span n p < |t-s|) :
    charge e f p / Dates.mass F.base A f ≤
      first cal A * Real.log B.N * (duration f / span n p)^2 +
        cal.K3 * (secondary f (cell F.base.T F.base.L0) / Dates.mass F.base A f) := by
  have w₁ := (location reg hit cost big adj iso off read fee u).1
  have v : ∀ x ∈ window e p, span n p ≤ |x-centre f| := by
    intro x hx
    have b := far loc sep hx
    have y := (abs_sub_le t (centre f) x).trans
      (add_le_add w₁ (abs_sub_comm _ _).le)
    linarith only [b,y]
  have np : 0 < (n:ℝ) := reg.size ▸ B.hN
  obtain ⟨G,q,c,_,_,b,l,_⟩ := reg.cert f iso
  have k : G.K₃ = cal.K3 := (constants G b l c).2
  have h := tail G q (span_pos p np) v
  have ss : G.ss = secondary f (cell F.base.T F.base.L0) := by
    unfold Profile.ss
    rw [q,l]; rfl
  rw [k,c,ss,show G.Dscale = primary f by rw [G.peak_eq,q];rfl] at h
  have lo := nonzero reg cost big
  rw [div_le_iff₀ lo]
  refine h.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (normalized reg iso) (by positivity [cal.cp] :
      0 ≤ (cal.c^3)⁻¹)) (sq_nonneg _)) le_rfl) ?_)
  exact le_of_eq (by unfold first;field_simp)

end
end CoulombR12.IntervalDetails
