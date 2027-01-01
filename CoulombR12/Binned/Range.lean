import CoulombR12.MarkCost.Marked

/-! Stopped histories have a uniform scale floor and a bound on the phase gap in every occupied bin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Binned
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

def Bound (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings) (B : GroupSystem n) :=
  ∀ i j : Fin n, i ≠ j → ∀ t ∈ Icc 0 B.t₁, Ranges B F.base A.A w.β i j t

theorem bounded (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {w₀ : Targets} {D Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F w A D Z Λ w₀ hn hc x →
      Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
      Graph.Terminal w D Z n → Bound F w A B := by
  obtain ⟨_,_,_,_,n₀,ok⟩ := proposition_bulk_proof.{0} F.base w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A.A A.ap w.c w.hc
  filter_upwards [eventually_ge_atTop n₀] with n l B w₀ D Z Λ hn hc x h s term i j ne t ht
  have e := (h.endpoint delta term).2.2
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := h.orbit
  obtain ⟨_,groups,_⟩ := ok n l _ _ _ _ sys s.state s.sep s.probe e.tree e.arms
  exact TreeVolume.embed_pair sys hn A.ap groups ne ht

def width (w : Coordinates.Range) (F : FlowData a T) := 2 * spanR F.base w.β

lemma width_one (w : Coordinates.Range) (F : FlowData a T) : 1 ≤ width w F := by
  unfold width
  linarith [(boundsR F.base w.β).1]

def Near (w : Coordinates.Range) (F : FlowData a T) (e : LocalEdge B) (Q : ℝ) :=
  B.N^(-(1/3:ℝ)) ≤ Q ∧ ∃ t ∈ Icc 0 B.t₁,
    ‖history B t e.left-history B t e.right‖ ≤ width w F * Q

lemma near (bd : Bound F w A B) (ht : t ∈ Icc 0 B.t₁) (l : B.qScale e.left e.right t ≤ Q) :
    Near w F e Q := by
  have a := bd _ _ e.property.2.2 t ht
  have b := (bd _ _ e.property.2.2.symm t ht).root
  refine ⟨a.lower.trans l,t,ht,?_⟩
  rcases min_le_iff.mp l with u|u
  · have g : ‖history B t e.left-history B t e.right‖ ≤ width w F := by
      rw [width,two_mul]
      exact (norm_sub_le ..).trans (add_le_add a.root b)
    exact g.trans (le_mul_of_one_le_right (zero_le_one.trans (width_one ..)) u)
  have a₁ : 0 ≤ B.r e.left e.right t := norm_nonneg _
  have a₂ := norm_nonneg (B.vRel e.left e.right t)
  have a₃ := inv_nonneg.mpr (Real.sqrt_nonneg (B.N*B.r e.left e.right t))
  change max (B.r e.left e.right t) ‖B.vRel e.left e.right t‖ ≤ _
  refine le_trans (max_le (by linarith : B.r _ _ _ ≤ Q) (by linarith)) ?_
  exact le_mul_of_one_le_left (by linarith) (width_one ..)

end
end CoulombR12.Binned
