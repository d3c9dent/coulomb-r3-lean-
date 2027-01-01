import CoulombR12.Measured.Separate

/-! Uniform threshold above the speed split, using the prescribed full-interval launch event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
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

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

open Initial (ud)
open Marks (wide cutoff)
open MarkPins (widen reserve)

def loss (A : Graph.Settings) (v : ℝ) := 3*Cuts.exponent A + 5*v

structure Tight (B : VlasovBackground) (A : Graph.Settings) (v : ℝ) : Prop where
  power : loss A v ≤ ud/4
  inflation : Graph.inflation B A.ψ ≤ ud/4

theorem fast_test (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (M C₀ : ℝ) (small : Tight F.base A v) (vp : 0 ≤ v) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℝ, Q ≤ 1 → (n:ℝ)^(-ud) < Q →
      Fast F A n Q (tolerance w F cal A M C₀ n v Q) := by
  let K := 16*growth F.toDensity*multiplier w F cal M C₀
  have kp : 0 ≤ K := by
    unfold K
    positivity [growth_pos F.toDensity,zero_lt_one.trans_le (lower w cal M C₀)]
  have z : loss A v < ud := lt_of_le_of_lt small.power (by linarith [Initial.ud_pos])
  have m : A.ψ ≤ ud := by
    unfold loss Cuts.exponent at z
    linarith only [z,vp,A.pp]
  have k := PinMoment.log_budget z kp 0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually k,Initial.fits F le_rfl,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with n pay fit n₁ Q high a
  have np := zero_lt_one.trans_le n₁
  have qp := (Real.rpow_pos_of_pos np _).trans a
  have cut : cutoff n ud ≤ (n:ℝ)^(-ud) :=
    Real.rpow_le_rpow_of_exponent_le n₁ (by unfold ud; norm_num)
  have c : cutoff n A.ψ < Q := lt_of_le_of_lt (le_trans
    (Real.rpow_le_rpow_of_exponent_le n₁ (show -(1/3:ℝ)+10*A.ψ ≤ -(1/3:ℝ)+10*ud
      by linarith)) cut) a
  have b := (Initial.wide_control n₁ Initial.ud_pos (cut.trans a.le) high).2
  let P := tolerance w F cal A M C₀ n v Q
  have p : 0 < P := mul_pos (zero_lt_one.trans_le (lower w cal M C₀)) (Marks.wide_pos np qp)
  have x : 16*growth F.toDensity*P ≤ wide n ud Q := by
    rw [pow_zero,mul_one] at pay
    apply le_trans _ (mul_le_mul_of_nonneg_left pay (Marks.radius_pos np qp).le)
    unfold P K tolerance Successive.cost loss wide
    exact le_of_eq (by ring)
  have g : P ≤ growth F.toDensity*P :=
    le_mul_of_one_le_left p.le (growth_one _ (Initial.ends F))
  have t : P + widen F P ≤ wide n ud Q := by
    unfold widen
    linarith only [x,g,p]
  refine ⟨c,(le_div_iff₀' (by positivity [growth_pos F.toDensity])).mpr (x.trans b),
    lt_of_lt_of_le (lt_add_of_pos_left _ p) (t.trans b),?_⟩
  have e := mul_le_mul_of_nonneg_left
    (show 2*widen F P ≤ 2*wide n ud Q by linarith only [t,p]) (growth_pos F.toDensity).le
  change reserve F P ≤ _
  unfold reserve
  linarith only [e,t,fit Q a.le]

end
end CoulombR12.Measured
