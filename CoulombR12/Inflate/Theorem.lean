import CoulombR12.Inflate.Witness
import CoulombR12.Volume.Ordinary

/-! The enlarged-edge integral on the actual ordinary and restored bridge reference laws. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}
open Route
open scoped Interval
variable {V : Type} [Fintype V] [DecidableEq V] {v y z : V} {p : V → RoughPin}
    {b : Frame V a T} {U : Frame.Pulses b C N} {pred : V → V} {S : Finset V}
open CoulombR3.Section3.Orbit Sync
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {σ : V → Fin n} {i₁ j₁ : Fin n}
    {U₀ : Frame.Pulses b C n} {H : ℝ} {F : FlowData a T}

open Coordinates (Range)
open Coordinates.Range (Branch)
open TreeVolume (Ed)
variable {ν : V → Measure RoughPin} [∀ i, SigmaFinite (ν i)]
    {w : Coordinates.Range}

lemma section_bound (hn₃ : 3 ≤ (n:ℝ)) (rp : 0 < R) (dp : 0 ≤ D)
    (edge : ∀ i ∈ S, b.edge (pred i) i) (U : Frame.Pulses b C n)
    (z : Controls a T R D n ν S)
    (pay : cost n D T a ζ (stretch b.B a T) 1 ≤ 1/(L*blockCount n)) (p : V → RoughPin) :
    lmarginal ν S (upper U pred S ζ) p ≤ price n L ^ S.card := by
  unfold upper
  split
  next free =>
    simpa only [Finset.prod_const] using
      (ordered hn₃ (stretch_pos b.B a T) zero_lt_one rp dp (geometry U edge free) z pay).integrate p
  simp [lmarginal]

def Unspecified (w : Coordinates.Range) (B : VlasovBackground) (u : Graph.Settings) (n : ℕ)
    (ν : V → Measure RoughPin) (S : Finset V) :=
  ∀ i ∈ S, ∃ (H : Full n) (q : Branch H) (η : ℝ) (j : Ed q),
    0 ≤ η ∧ η ≤ 1/18 ∧ ν i ≤ Volume.ordinaryLaw w B u η q j

omit [Fintype V] [DecidableEq V] [∀ i, SigmaFinite (ν i)] in
lemma controls (a : Volume.OrdinaryFees w B u n) (h : Unspecified w B u n ν S) :
    Controls u.Tbar B.T (Volume.extent w B) (Volume.constant w B u) n ν S := by
  intro i hi
  obtain ⟨H,q,η,j,l,r,v⟩ := h i hi
  obtain ⟨m,p,z⟩ := (a.control q l r j).dom
  exact ⟨m,p,v.trans z⟩

/-- R12, encounter:inflate. The field and the reference densities are chosen before n.
The majorant itself involves no witnesses, root integration or independent shell lists. -/
theorem lemma_inflate (w : Coordinates.Range) (B : VlasovBackground)
    (field : RoughSpatialField) (u : Graph.Settings) (zp : 0 < u.ζ)
    (lo : 0 ≤ min u.κ (10*u.a)) (xp : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] {S : Finset V}
      {b : Frame V u.Tbar B.T} {C : ℝ} {ν : V → Measure RoughPin}
      [∀ i, SigmaFinite (ν i)] {pred : V → V}, b.B = field →
    (∀ i ∈ S, b.edge (pred i) i) → Unspecified w B u n ν S →
    ∀ U : Frame.Pulses b C n, Measurable (upper U pred S u.ζ) ∧
      (∀ p, lmarginal ν S (upper U pred S u.ζ) p ≤ price n L ^ S.card) ∧
      price n L ^ S.card ≤ 1 ∧
      ∀ {σ : V → Fin n} {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
        {p : V → RoughPin} {H : ℝ}, Witness B u σ pred S U hn hc p H →
        (ratioTree B u σ pred S hn hc)^(5/4:ℝ) ≤ upper U pred S u.ζ p ∧
        ratioTree B u σ pred S hn hc ≤ upper U pred S u.ζ p := by
  have d : 0 ≤ Volume.constant w B u := zero_le_one.trans (le_max_left ..)
  filter_upwards [Volume.ordinary_fees w B u,tendsto_natCast_atTop_atTop.eventually
    (room zp d B.hT.le u.tp.le xp (stretch field u.Tbar B.T) 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3:ℝ))]
    with n f c hn₃ V _ _ S b C ν _ pred eq edge h U
  rw [←eq] at c
  exact ⟨upper_meas ..,section_bound hn₃ (Volume.extent_pos w B) d edge U (controls f h) c,
    pow_le_one₀ bot_le (price_le hn₃ xp),fun y => upper_bound y edge rfl zp lo⟩

end
end CoulombR12.Inflate
