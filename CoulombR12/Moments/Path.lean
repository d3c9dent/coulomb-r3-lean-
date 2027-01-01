import CoulombR12.Moments.Sheet

/-! Lemma l:pinmoments (c). The sum is taken inside the common-time integral over every path edge of the synchronized cycle. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Moments
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (w : Lane cal u r Λ d M l P)
    (w' : Lane cal u r Λ d M l Q)
open CoulombR3.Section3.PinMoment (growth delay perPin perPin_nn edge
  left right synchronized loop_in beside pathIntegral)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
variable {Δ v₁ : ℝ} {i₀ : LocalEdge P}
    {C : Finset (Sym2 H.verts)} {j₁ i₁ : Sym2 H.verts}
variable {S S' : Set (Sym2 (Fin n))}

include w w' in
theorem syncmoment
    (lim : Limits (Scales.params r l) cal u k K d a n)
    (time : Sheet B u r l k d M K H hn hc S τ)
    (time' : Sheet B u r l k d M K H hn hc' S' τ)
    (ch : Chord B u a H hn hc C j₁) (ch' : Chord B u a H hn hc' C j₁)
    (cnt : C.card ≤ k) (sync : synchronized H S C j₁) (sync' : synchronized H S' C j₁) :
    (∀ i ∈ C, ¬marked B u.ψ (edge H hn hc i) ∧ ¬marked B u.ψ (edge H hn hc' i)) ∧
    pathIntegral τ H hn hc hc' C j₁ ≤ (n:ℝ)^(-3*a/2) := by
  have c := together w w'
  have s : Limits (Scales.params r l) cal u k K d a P.N := by rw [c.np]; exact lim
  have s' : Limits (Scales.params r l) cal u k K d a Q.N := by rw [c.nq]; exact lim
  refine ⟨fun i m => ⟨ch.off w s m,ch'.off w' s' m⟩,?_⟩
  let x := fun i => pin (τ (embedEdge H i))
  let e := edge H hn hc j₁
  let f := edge H hn hc' j₁
  have per (i) (h : i ∈ C.erase j₁) :
      both e f (common P Q) (x i) ≤ 4*perPin (Scales.params r l) K u.A d a n := by
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp h
    have f₁ := (first_mono w.data.setup.h0 (left (Q:=Q)) (Subset.refl _)).trans
      (single w ch s time cnt sync m ne)
    have f₂ := (first_mono w'.data.setup.h0 (right (P:=P)) (Subset.refl _)).trans
      (single w' ch' s' time' cnt sync' m ne)
    rw [c.np] at f₁
    rw [c.nq] at f₂
    exact (c.both_le e f measurableSet_Icc (Subset.refl _) (x i)).trans (by
      unfold x e f
      linarith)
  have ig (i) (_ : i ∈ C.erase j₁) : IntegrableOn (fun z => |z-x i| * sec e f z) (common P Q) :=
    (((continuousOn_id.sub continuousOn_const).abs).mul (c.cont e f)).integrableOn_compact isCompact_Icc
  unfold pathIntegral
  rw [integral_finsetSum _ ig]
  apply (Finset.sum_le_sum per).trans
  have nn := perPin_nn (a:=a) (d:=d) (Scales.params r l) (zero_lt_one.trans_le lim.kp) u.ap
    (show (3:ℝ) ≤ n by exact_mod_cast hn)
  rw [Finset.sum_const,nsmul_eq_mul]
  have bound : ((C.erase j₁).card:ℝ) ≤ (k:ℝ) :=
    by exact_mod_cast (Finset.card_erase_le (s:=C) (a:=j₁)).trans cnt
  exact (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ 4*perPin (Scales.params r l) K u.A d a n)).trans
    (by rw [← mul_assoc,mul_comm (k:ℝ)]; exact lim.total)

end
end CoulombR12.Moments
