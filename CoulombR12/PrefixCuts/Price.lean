import CoulombR12.PrefixCuts.Boundary

/-! The individual primitive and the primitive of the force difference at an incident mark. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixCuts
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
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
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Cuts (exponent)
open Successive
open PrefixVolume (Presented)
open FixedCoordinates (Prepared)
set_option maxRecDepth 4096

open Restoration (edge_cross Bridges)
variable {t' : Pins.Times n} {ρ' : H.verts → ℝ} {p : Scales.Tiny w ε}
    (v₀ : BridgeEstimates.Bounds p cal₀ A Λ β M K d D Z (exponent A) k n)
    (h : Prepared w cal₀ A Λ β d M ε D Z r H hn hc)
    (h' : Prepared w cal₀ A Λ β d M ε D Z r H hn hc')
    (f : Response.Record w B A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w B A M K d Z k b r hn hc' q t' ρ' U Y₀ o)
    (pr : Priority G root parent child tags weak)

variable {i₀ j₀ : Fin n}
    (mark : Marks.marked B A.ψ (labels hn hc s(i₀,j₀)))
    (mark' : Marks.marked B A.ψ (labels hn hc' s(i₀,j₀)))
    (costs : Cuts.Limit w cal₀ A C n) (scale : Budget w A n v q₁)

include h mark in
lemma except_one (reg : ExteriorBounds.Regime w cal₀ A) (ne : i₀ ≠ j₀) :
    Restore.untouched w B A.A (exponent A) P i₀ {j₀} := by
  intro j ij notin
  have m : j₀ ≠ j := fun a => notin (Finset.mem_singleton.mpr a.symm)
  have e : Marks.marked B A.ψ (labels hn hc s(j₀,i₀)) := by
    rw [Sym2.eq_swap]
    exact mark
  have b := incident h reg ne.symm ij m e
  rw [h.physical.size] at b
  exact (Restore.physical_price h.data hn hc ij).trans b

include v₀ h mark costs scale in
lemma paid_one (ne : i₀ ≠ j₀) (speed : q₁ ≤ (labels hn hc s(i₀,j₀)).initialScale)
    (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
    ‖Restore.unpaid B P i₀ t‖ ≤ factor w * cost A n v q₁ := by
  have m := Restore.individual (BridgeEstimates.actual_prefix h) (v₀.allReady h)
    (by simpa using ne : i₀ ∉ ({j₀} : Finset (Fin n))) (except_one h mark v₀.reg ne)
    (w.hβγ.trans v₀.small).le costs.n₁ ⟨le_rfl,h.physical.nn⟩ ht
  rw [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one] at m
  have a := Cuts.height h.data v₀.reg.fine v₀.thresh mark
  have b := (Restore.impulse h.physical hn ne (h.data.cert _ (h.data.marks _ mark))
    (by positivity) a ⟨le_rfl,h.physical.nn⟩ ht).trans
    (Restore.allowance_mono (by positivity) scale.pos speed le_rfl)
  apply le_trans _ (scale.sum costs)
  have u : 0 ≤ Restore.allowance cal₀ n q₁ ((n:ℝ)^(101*A.ψ)) := (norm_nonneg _).trans b
  have y : 0 ≤ Restore.restFee w (exponent A) n 1 :=
    (by unfold Restore.restFee; positivity [Restoration.Rp (exponent A) (zero_lt_one.trans_le costs.n₁)])
  refine (norm_le_norm_sub_add _ (∫ r in (0:ℝ)..t, single P i₀ j₀ r)).trans ?_
  exact (add_le_add m b).trans (by unfold Cuts.impulse; linarith only [u,y])

include v₀ h h' mark mark' costs scale in
lemma paid_both (ne : i₀ ≠ j₀) (speed : q₁ ≤ (labels hn hc s(i₀,j₀)).initialScale)
    (speed' : q₁ ≤ (labels hn hc' s(i₀,j₀)).initialScale) :
    Restore.residual B P Q i₀ (factor w * cost A n v q₁) := by
  intro s hs t ht
  have m := Restore.sub_copies (BridgeEstimates.actual_prefix h) (BridgeEstimates.actual_prefix h') (v₀.allReady h)
    (v₀.allReady h') (by simpa using ne : i₀ ∉ ({j₀} : Finset (Fin n)))
    (except_one h mark v₀.reg ne) (except_one h' mark' v₀.reg ne)
    (w.hβγ.trans v₀.small).le costs.n₁ hs ht
  rw [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one] at m
  have e := Cuts.amount (h.twin h') h.data h'.data v₀.reg.fine v₀.thresh
    ne scale.pos mark mark' speed speed' s hs t ht
  exact (norm_le_norm_sub_add _ (∫ r in s..t, kick P Q i₀ j₀ r)).trans
    ((add_le_add m e).trans (scale.sum costs))

end
end CoulombR12.PrefixCuts
