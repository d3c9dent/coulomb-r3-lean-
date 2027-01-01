import CoulombR12.CutDetails.Trace

/-! Preserve the speed factor in the marked weight and control either orientation of the impulse. -/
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

lemma weight_eq (p : Dates.Ready cal A w.p Λ d M P) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) {i j : Fin n} (ne : i ≠ j) :
    bulkWeight P B.T A.A i j = Marks.weight (labels hn hc s(i,j)) B.T A.Tbar A.A := by
  let e := labels hn hc s(i,j)
  have eq : Marks.weight e B.T A.Tbar A.A = bulkWeight P B.T A.A e.left e.right :=
    P.pulseWeightMeasure_real_univ _ _ p.setup.h0 e.property.2
      (Repeat.regular e p.setup.h0 le_rfl).pos B.hT A.tp A.ap p.setup.n₃ p.stop
  change _ = Marks.weight e _ _ _
  rw [eq]
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,j) (by simpa using ne)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,bulkWeight_symm P B.T A.A i j]

lemma mark (h : Prepared w cal A Λ β d M ε D Z r H hn hc)
    (ne : i₀ ≠ j₀) (qp : 0 < q₁)
    (tag : Marks.marked B A.ψ (labels hn hc s(i₀,j₀)))
    (floor : q₁ ≤ (labels hn hc s(i₀,j₀)).initialScale) :
    bulkWeight P B.T A.A i₀ j₀ ≤ (n:ℝ)^exponent A/q₁ := by
  have u := (h.data.test.marked_bound tag).1
  rw [h.data.size,← weight_eq h.data hn hc ne] at u
  apply (le_div_iff₀' qp).mpr
  refine (mul_le_mul_of_nonneg_right floor ?_).trans u
  rw [weight_eq h.data hn hc ne]
  exact measureReal_nonneg

lemma light (h : Prepared w cal A Λ β d M ε D Z r H hn hc)
    (ne : i₀ ≠ j₀) (qp : 0 < q₁) (l : q₁ ≤ 1)
    (m : Graph.total B A (labels hn hc s(i₀,j₀)) P.t₁ ≤ P.N^exponent A) :
    bulkWeight P B.T A.A i₀ j₀ ≤ (n:ℝ)^exponent A/q₁ := by
  rw [h.data.size] at m
  exact (physical_price h.data hn hc ne).trans (m.trans
    (le_div_self (by positivity) qp l))

open Restoration (one_cont edgeX)
lemma movement (x₁ : Prepared w cal A Λ β d M ε D Z r H hn hc)
    (ne : i₀ ≠ j₀) (qp : 0 < q₁)
    (h : bulkWeight P B.T A.A i₀ j₀ ≤ (n:ℝ)^exponent A/q₁)
    (hs : s ∈ Icc 0 P.t₁) (hu : u ∈ Icc 0 P.t₁) :
    ‖∫ t in s..u, single P i₀ j₀ t‖ ≤ 2*unit w B A n q₁ := by
  have x := BridgeEstimates.actual_prefix x₁
  have ph := x.ph
  obtain ⟨_,_,_,_,s₀,sys⟩ := x.sys
  have e : single P i₀ j₀ = bulkPairForce P i₀ j₀ := by
    funext t; unfold bulkPairForce single edgeX; rw [ph.size]
  have a (v) (hv : v ∈ Icc 0 P.t₁) : ‖∫ t in (0:ℝ)..v, single P i₀ j₀ t‖ ≤ unit w B A n q₁ := by
    rw [e]
    have q := norm_integral_bulkPairForce_sum_le sys i₀ {j₀} (by simpa using ne)
      hv.1 (hv.2.trans_eq sys.2.2.2.1)
    simp only [Finset.sum_singleton] at q
    exact q.trans (impulse x₁ ne qp h hv)
  have c := one_cont ph i₀ j₀
  rw [← intervalIntegral.integral_interval_sub_left
    (c.mono (uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ hu)).intervalIntegrable
    (c.mono (uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ hs)).intervalIntegrable,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (a u hu) (a s hs))


end
end CoulombR12.CutDetails
