import CoulombR12.Seeds.Valid

/-! Summing all finite graph specifications and their scale multiplicities. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Seeds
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
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}



open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)


open TreeVolume (project Held)
open Specification (Lengths Routes)
open Volume (tagged paired)
open FirstEquality (coefficient)
open Coordinates.Range (LocalLock)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Chords (inside outside)
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
    {a₀ : Specification.Route w H}
    {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ θ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q} {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}
open scoped CoulombR12.Volume

open FirstEquality (power power_le power_one power_times power_plus power_zero power_nn size_tree)
open CoulombR12.Tree (d₀)
open Budget (unit unit_fin unit_real)
open Specification (Cases entryFee encode route_sum)
variable {X₃ K₁ C₂ : ℝ} {J₀ : ℕ} {sizes : Full n → ℕ} {c₂ : ℝ≥0∞} 
    {G : Book w sizes}

theorem sum (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z C θ : ℝ) (k b J₀ : ℕ) (vp : 0 < v) (bill : affordable w v)
    (cp : 0 < C₂) (xp : 0 < X₃) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop,
      (∑ t : Routes w n, charge F w A Z v C θ k b J₀ C₂ t) ≤
        ENNReal.ofReal (J * (n:ℝ)^(-10*θ+2*X₃+X₃)) := by
  obtain ⟨J,j,t⟩ := route_sum w
    (base_pos (F:=F) (w:=w) (A:=A) (Z:=Z) (C:=C) (k:=k) (b:=b) cp)
    (-10*θ+2*X₃) (-10*θ+2*X₃+d₀+(J₀+1+3*w.g:ℕ)) (Budget.cap w Z k b) xp
  refine ⟨J,j,?_⟩
  filter_upwards [bridge w F.base A v xp,Budget.scales w xp,eventually_ge_atTop 3] with n h l u
  have q : 3 ≤ (n:ℝ) := by exact_mod_cast u
  exact t n (blockCount n) (by omega) (one_le_blockCount q) _
    (valid_cost (by linarith) vp bill h l)

lemma offered {K₀ : ℝ≥0∞}
    (sz : ∀ H, (sizes H:ℝ≥0∞) ≤ ENNReal.ofReal C₂ ^ Fintype.card H.verts * K₀) :
    (∑ j : Cases w n sizes, offer F w A ε Z v C θ k b J₀ c₂ j.1) ≤
      ENNReal.ofReal (2*(n:ℝ)^ε) * K₀ * c₂ *
        (∑ t : Routes w n, charge F w A Z v C θ k b J₀ C₂ t) := by
  rw [Fintype.sum_sigma,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  change (∑ _ : Fin (sizes t.1), offer F w A ε Z v C θ k b J₀ c₂ t) ≤ _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_left (sz t.1) _).trans ?_
  unfold offer charge
  split
  · unfold price invoice;exact le_of_eq (by ring)
  simp

end
end CoulombR12.Seeds
