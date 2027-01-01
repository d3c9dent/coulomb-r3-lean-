import CoulombR12.UnforcedCut.Full

/-! If the slow reading was chosen for the inner integral, another pin takes one of the roles. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.UnforcedCut
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open Interior (innerLaw)
open Specification (Route Seat)
open TreeVolume (project pack pre)
open Returns (Force growth growth_pos growth_one)
open CoreForce (Follows)
open KeplerVolume (clock)
open DoubleVisit (ValidPin)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move Force.go
variable {a σ d v r q B : ℝ} {w : Coordinates.Range} {F : FlowData a σ} {n : ℕ}
    {H : Full n} {a₀ : Route w H} {P : GroupSystem n} {V : Fin n → Force σ}
    {x₀ y₀ : H.verts} {j : Ed a₀.q}
    {v₁ : Times a₀.q} {y₁ : Phases (Ed a₀.q) × PhasePoint}
open Restoration (linkAt no_repeat)
open WindowTest (Ring)
open VelocityTest (code)
variable {N i l m : ℕ} {p : Sym2 (Fin n)}
open CutPath (Line vertex chord edge)
open OtherLarge (tip foot)
open RootMove (Space recorded Chart DataAt)
open CutWindow (gap Close)
variable {X Y : Fin n → PhasePoint} {g g' : Ed a₀.q → RoughPin}
    {z : PhasePoint × PhasePoint} {f : Chart a₀} {s t c : ℝ} {i₀ l₀ : Fin n}
    {d₀ : Line a₀ N} {b : Space a₀}
open Returns.Chart (Twin)
open AnchorMeasure (allows amount amount_meas roots integrate)
open Interior (size size_center)
open CutControl (ends Fits Large Aligned Allowed)
variable {τ : ℝ} {L : Volume.Shell a₀.q} {A : Graph.Settings} {cal : Calibration F.base}
    {ν : Ed a₀.q → Measure RoughPin} [∀ j, SigmaFinite (ν j)]
    {j₂ : Ed a₀.q} {E : Set (Ed a₀.q → RoughPin)} {K : Set Twin} {M M₁ : ℝ≥0∞}
    {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {s₀ : Set B} {record : B → Space a₀} {initial : B → Fin n → PhasePoint}
open CutAverage (row)
open FirstEquality (power)
variable {C : ℝ≥0∞} {test : (Ed a₀.q → RoughPin) → Prop}
open FirstEquality (power_le power_plus power_zero)
open Returns.Chart (multiplier multiplier_pos)
open Marks (raw)
open CutControl (mass pad pad_big)
open CutAverage (price whole)
open CutMarginal (matchesAll Point Outer)
variable {Q p ξ ρ ω : ℝ} {U : Force σ}
open Returns (Weights Threshold)
open CutRate (pay rate)
open CutVisits (Bound Model)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)} {D : ℝ} {good : i < d₀.len}
open CutTest (Budget Plain Window event Extra)
open PeakTree (Index level)
open CutControl (scale widen gap₀)
open CutVisits (total)
open DoubleVisit (Twice base)
open CoulombR12.Tree (μ₀ μ₁)
open ChordReturn (scales)
variable {δ : ℝ} (bd : Budget F S w A n N D τ) (small : τ ≤ μ₁/1000)
    (dp : 0 ≤ δ) (du : δ ≤ 1-μ₁/3) (live : Plain a₀ N v)
open CutFree (Admits pick radius tests bill band exponent)
variable (arg : DataAt F a₀ P 0 v (CutFree.radius n δ) b)
    (start : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (path : RootMove.controls F 0 a₀ v (d₀.f 0).val (N+1) f)
    (enter : Twice P (vertex d₀ 0) (vertex d₀ d₀.len)
      (cell σ F.base.L0) (CutFree.radius n δ))
    {k₀ : ↥(internal a₀)}

def slot (d₀ : Line a₀ N) (i : Fin d₀.len) : ↥(internal a₀) :=
  ⟨edge d₀ i.val,CutPath.mem d₀ i.isLt⟩

lemma diff (d₀ : Line a₀ N) (i : Fin d₀.len) :
    ∃ l : Fin d₀.len, slot d₀ l ≠ slot d₀ i := by
  obtain ⟨l,m,r⟩ := CutPath.neighbour d₀ i.isLt
  refine ⟨⟨l,m⟩,fun h => ?_⟩
  have := CutPath.unique d₀ m i.isLt (congrArg Subtype.val h)
  omega

def other (d₀ : Line a₀ N) (k₀ : ↥(internal a₀)) (i : Fin d₀.len) :=
  if k₀ = slot d₀ i then slot d₀ (diff d₀ i).choose else k₀

lemma ne (d₀ : Line a₀ N) (k₀ : ↥(internal a₀)) (i : Fin d₀.len) :
    (other d₀ k₀ i).val ≠ edge d₀ i.val := by
  intro h
  have e : other d₀ k₀ i = slot d₀ i := Subtype.ext h
  unfold other at e
  split at e
  · exact (diff d₀ i).choose_spec e
  contradiction

def quiet (d₀ : Line a₀ N) (k₀ : ↥(internal a₀)) (s : ℝ) (i : Fin d₀.len) :=
  {h : Source a₀ | ‖(pre (h.2.2 (other d₀ k₀ i))).2‖ ≤ s}

lemma known (d₀ : Line a₀ N) (k₀ : ↥(internal a₀)) (s : ℝ) (i : Fin d₀.len) :
    MeasurableSet (quiet d₀ k₀ s i) :=
  measurableSet_le (TreeVolume.pre_cont.snd.measurable.comp
    ((measurable_pi_apply _).comp measurable_snd.snd)).norm measurable_const

theorem separate (d₀ : Line a₀ N) (h : Source a₀) (r : ℝ)
    (e : ‖(pre (h.2.2 k₀)).2‖ ≤ s) :
    Admits d₀ h h.2 r (quiet d₀ k₀ s) := by
  intro q i m
  by_cases y : k₀ = slot d₀ i
  · let l := (diff d₀ i).choose
    have d : k₀ ≠ slot d₀ l := by rw [y];exact (diff d₀ i).choose_spec.symm
    change q ≤ max r ‖(pre (h.2.2 (slot d₀ i))).2‖ at m
    rw [←y] at m
    by_cases u : ‖(pre (h.2.2 (slot d₀ l))).2‖ ≤ s
    · refine ⟨i,?_,?_⟩
      · rw [y] at m;exact m
      change ‖(pre (h.2.2 (other d₀ k₀ i))).2‖ ≤ s
      rw [other,ite_eq_left y]
      exact u
    refine ⟨l,m.trans (max_le_max le_rfl (e.trans (le_of_not_ge u))),?_⟩
    change ‖(pre (h.2.2 (other d₀ k₀ l))).2‖ ≤ s
    rwa [other,ite_eq_right d]
  refine ⟨i,m,?_⟩
  change ‖(pre (h.2.2 (other d₀ k₀ i))).2‖ ≤ s
  rwa [other,ite_eq_right y]

end
end CoulombR12.UnforcedCut
