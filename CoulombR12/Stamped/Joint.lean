import CoulombR12.Stamped.Fees

/-! The stamped integral with an arbitrary prescribed interior and a joint estimate on the charged exterior. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Stamped
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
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

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open Measured (Ready Live saving)
open Successive (rank Exterior list low)
attribute [local irreducible] Density.move
variable {P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}


open FirstEquality (picture snap watch code picture_meas code_meas)
open TreeVolume (Config pack Cell)
open Volume (payment Admitted weak weakFactor)
variable {u : Times q₀ → H.verts → ℝ} {R R' : Set (State n × Times q₀)}
    {f : State n × Times q₀ → ℝ≥0∞} {g : Config (Ed q₀) → ℝ≥0∞}
    {τ : State n → ℝ} {Ω : State n → Ed q₀ → Measure ℝ} {y₀ : State n}
    {S : Finset (Ed q₀)} {J₂ : SimpleGraph H.verts}

open Restriction (Source Envelope Prepared Plan Majorant)
open Measured (Data times points Band)
open scoped CoulombR12.Volume
open Volume (iid total clock)
variable {ask : GroupSystem n → Times q₀ → Prop} {c₁ : State n → ℝ≥0∞}
variable (src : Source F w cal₀ A Λ β d M ε D Z k b i J₁ q₀ m o u U Y₀ α use L τ Ω R ask)
    (env : Envelope F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f g)
open MixedPins (weakPrice totalPrice equal extCost graph paid room pathTime)
variable {D₀ : Finset (Ed q₀)} {L₀ ρ₁ : ℝ} {c₂ : ℝ≥0∞}
    {p₀ : Ed q₀ → RoughPin}
    {ν : Ed q₀ → Measure RoughPin} {h : Config (Ed q₀) → ℝ≥0∞} {B₂ : ℝ≥0∞}
open Volume (laws)
open TreeVolume (integrate)
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (plan : Plan F A q₀ m u U α root D₀ S J₂ ask)
    (major : Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f D₀ h)

open TreeVolume (stamp bridges)
open Restriction (localCost margin)
open Volume (ordinaryLaw ceiling)
open Counting (feasible prob Tags)
variable {P₁ : ℝ} {n₃ : 3 ≤ (n:ℝ)}

variable (within₀ : Within σ P₁ q₀ ask)
open TreeVolume (infR spanR)

variable (covered : Covers q₀ U D₀ S)

def outer (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (q : Branch H) (U : Set (Sym2 (Fin n))) (D S : Finset (Ed q)) (L P : ℝ) :=
  extCost q U S L * ((feasible q.tree (blockCount n) P).card *
    ∏ j ∈ Dᶜ \ S, fee w B A q j)

include env within₀ prep plan major covered in
lemma section_bound (mg : Measurable g) (p : Ed q₀ → RoughPin) (z : PhasePoint) :
    lmarginal (laws w cal₀ A v L U) D₀ᶜ (fun q => g (q,z)) p ≤
      h (p,z) * outer w F.base A q₀ U D₀ S L₀ P₁ := by
  by_cases m : ∃ q, g (q,z) ≠ 0
  · obtain ⟨q,t⟩ := m
    obtain ⟨P,hn,hc,data,_⟩ := env.witness (p:=q) (z:=z) (pos_iff_ne_zero.mpr t)
    have n₃ : 3 ≤ (n:ℝ) := by exact_mod_cast hn
    have sub : S ⊆ D₀ᶜ := fun j a => Finset.mem_compl.mpr
      (fun b => Finset.disjoint_left.mp plan.dis b a)
    rw [outer,←mul_assoc]
    refine restrict (box:=boxes σ n₃ q₀) (fun j i => TreeVolume.stamp_meas
      (F.ha.trans_le F.haT) n₃ (j i)) sub
      (mg.comp (measurable_id.prodMk measurable_const))
      (single prep covered data.real.pair_tag n₃)
      (fun y t => envelope env within₀ n₃ _ y z t) ?_
    intro q l
    have t := env.exterior prep.ready plan.pr plan.home plan.away plan.scope prep.delta prep.term
      prep.ok prep.lim prep.pay plan.dis plan.fx plan.sector (.inl rfl) mg
      (p₀:=q) (z₁:=z) (c₂:=h (p,z)) (by
        intro y r P hn hc a t
        have e : equal D₀ᶜ p y := fun j hj => (r j (mt (@sub j) hj)).trans (l j hj)
        exact major p z y e P hn hc a t)
    simpa only [ENNReal.rpow_one] using t
  push Not at m
  simp only [m,lmarginal,lintegral_zero,zero_le]

include src prep plan major within₀ covered in
theorem designated (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f)
    (mh : Measurable h) :
    payment F.base Ω R f ≤ Restriction.factor F w A Z v k b q₀ *
      (localCost (laws w cal₀ A v L U) D₀ h * outer w F.base A q₀ U D₀ S L₀ P₁) := by
  obtain ⟨g,mg,e,b⟩ := src.upper prep plan mt mr mf
  exact b.trans (mul_le_mul_right (Restriction.integrate_margin mg mh
    (section_bound e prep plan major within₀ covered mg)) _)

end
end CoulombR12.Stamped
