import CoulombR12.Restriction.Local

/-! Fubini and the two estimates for the integrated exterior, uniform over all realisations of the inside. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restriction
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

lemma integrate_margin [∀ j, SigmaFinite (ν j)]
    (mg : Measurable g) (mh : Measurable h)
    (ctrl : ∀ p z, lmarginal ν D₀ᶜ (fun q => g (q,z)) p ≤ h (p,z) * c₂) :
    integrate ν g ≤ localCost ν D₀ h * c₂ := by
  have a : Measurable (fun z => lmarginal ν D₀ (fun q => h (q,z)) 0) :=
    (mh.comp ((measurable_updateFinset.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right'
  rw [integrate,lintegral_prod_symm _ mg.aemeasurable,localCost,←lintegral_mul_const _ a]
  apply lintegral_mono
  intro z
  have b : Measurable (fun q => g (q,z)) := mg.comp (measurable_id.prodMk measurable_const)
  have e := lmarginal_union ν _ b (disjoint_compl_right (a:=D₀))
  rw [Finset.union_compl] at e
  dsimp only
  rw [lintegral_eq_lmarginal_univ (f:=fun q => g (q,z)) (μ:=ν) (0 : Ed q₀ → RoughPin),e]
  refine (lmarginal_mono (g:=fun p => h (p,z) * c₂) (fun p => ctrl p z) _).trans ?_
  unfold lmarginal
  exact (lintegral_mul_const _ (mh.comp (measurable_updateFinset.prodMk measurable_const))).le

include env prep plan major in
theorem Envelope.power (mg : Measurable g) (mode : ρ₁ = 1 ∨ ρ₁ = 5/4)
    (p : Ed q₀ → RoughPin) (z : PhasePoint) :
    lmarginal (laws w cal₀ A v L U) D₀ᶜ (fun q => g (q,z)^ρ₁) p ≤
      h (p,z)^ρ₁ * outside (laws w cal₀ A v L U) U D₀ S L₀ := by
  have sub : S ⊆ D₀ᶜ := fun j a => Finset.mem_compl.mpr
    (fun b => Finset.disjoint_left.mp plan.dis b a)
  rw [outside,←mul_assoc]
  apply const_margin sub ((mg.comp (measurable_id.prodMk measurable_const)).pow_const ρ₁)
  intro q l
  apply env.exterior prep.ready plan.pr plan.home plan.away plan.scope prep.delta prep.term
    prep.ok prep.lim prep.pay plan.dis plan.fx plan.sector mode mg
  intro y r P hn hc a t
  have he : equal D₀ᶜ p y := fun j hj => (r j (mt (@sub j) hj)).trans (l j hj)
  have u := major p z y he P hn hc a t
  rw [ENNReal.rpow_one] at u
  exact ENNReal.rpow_le_rpow u (by rcases mode with rfl|rfl <;> norm_num)

include env prep plan major in
theorem Envelope.bound (mg : Measurable g) (mh : Measurable h) :
    integrate (laws w cal₀ A v L U) g ≤
      localCost (laws w cal₀ A v L U) D₀ h * outside (laws w cal₀ A v L U) U D₀ S L₀ := by
  apply integrate_margin mg mh
  intro p z
  simpa only [ENNReal.rpow_one] using env.power prep plan major mg (.inl rfl) p z

end
end CoulombR12.Restriction
