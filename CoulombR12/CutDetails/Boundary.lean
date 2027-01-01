import CoulombR12.CutDetails.Charge

/-! Charges on the boundary of a retained component, including separate marks. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CutDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Restore
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

open Restoration (width width_nn Bridges count_trail linkAt no_repeat deleted_bill Close segment backwards
  edge_eq dv err_c phase_nn apart)
variable {X M₀ u₀ : ℝ} {J₀ : SimpleGraph H.verts}

open PinMoment (hν)
variable {E G H₀ R₁ : ℝ}

open Restoration (fraction)
variable {P₀ C₀ : ℝ}

open FixedCoordinates (Prepared)
open Cuts (exponent)
variable {q₁ : ℝ} {i₀ j₀ : Fin n}

/-- The same cost applies to light crossings, to chords controlled by
a light crossing, and to marks with initial speed at least q. -/
def toll (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (N q : ℝ) :=
  4*unit w B A N q

lemma two (h : Prepared w cal A Λ β d M ε D Z r H hn hc)
    (h' : Prepared w cal A Λ β d M ε D Z r H hn hc')
    (ne : i₀ ≠ j₀) (qp : 0 < q₁)
    (p : bulkWeight P B.T A.A i₀ j₀ ≤ (n:ℝ)^exponent A/q₁)
    (q : bulkWeight Q B.T A.A i₀ j₀ ≤ (n:ℝ)^exponent A/q₁) :
    expense P Q i₀ j₀ (toll w B A n q₁) := by
  intro s hs u hu
  have arc := uIcc_subset_Icc hs hu
  unfold Restoration.kick
  rw [intervalIntegral.integral_sub
    ((Restoration.one_cont h.physical _ _).mono (arc.trans PinMoment.left)).intervalIntegrable
    ((Restoration.one_cont h'.physical _ _).mono (arc.trans PinMoment.right)).intervalIntegrable]
  apply (norm_sub_le ..).trans
  apply (add_le_add (movement h ne qp p (PinMoment.left hs) (PinMoment.left hu))
    (movement h' ne qp q (PinMoment.right hs) (PinMoment.right hu))).trans
  unfold toll
  linarith

structure Boundary (T : Twin P Q) (B : VlasovBackground)
    (A : Graph.Settings) (c : Scene H) (V : Set H.verts) (L : ℝ) : Prop where
  side : Side T B A c V (exponent A) L
  light : ∀ x y : H.verts, H.Adj x y → Light T B A H (exponent A) s(x,y) →
    expense P Q x.val y.val L

theorem boundary (h : Prepared w cal A Λ β d M ε D Z r H hn hc)
    (h' : Prepared w cal A Λ β d M ε D Z r H hn hc')
    (qp : 0 < q₁) (l : q₁ ≤ 1)
    (span : c.forest ≤ H.coe)
    (m : ∀ j ∈ H.edgeSet, j ∈ c.distinguished →
      Marks.marked B A.ψ (Centres.l (h.twin h') j) ∧
      Marks.marked B A.ψ (Centres.rgt (h.twin h') j))
    (e : Cuts.Retained (h.twin h') B A c V q₁) :
    Boundary (h.twin h') B A c V (toll w B A n q₁) := by
  refine ⟨⟨?_,e.agree,?_,fun x i y j a => Or.inl (e.special x i y j a)⟩,?_⟩
  · unfold toll
    exact mul_nonneg (by norm_num) (unit_nn w B A (by exact_mod_cast (show 1 ≤ n by omega)) qp)
  · intro x i y j b
    rcases e.cut x i y j b with f|⟨t,k,k'⟩
    · exact Or.inl f
    have u : H.Adj x y := span b
    obtain ⟨z,z'⟩ := m s(x.val,y.val) u t
    exact Or.inr ⟨z,two h h' u.ne qp (mark h u.ne qp z k) (mark h' u.ne qp z' k')⟩
  · intro x y u s
    exact two h h' u.ne qp (light h u.ne qp l s.1) (light h' u.ne qp l s.2)

end
end CoulombR12.CutDetails
