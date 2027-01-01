import CoulombR12.WordBounds.Lag

/-! Exterior walks on a fixed support without any agreement of interior marks or a selection hypothesis for the interior graph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

def scoreAt (k : ℕ) (w : Coordinates.Range) (B : VlasovBackground) (A : Settings)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (m : ℕ) :=
  supportMass (one_le_blockCount (by exact_mod_cast hn : 3 ≤ (n:ℝ))) n A.ζ
    (Exterior.cutoff w.R m k) (sums B A f P.t₁) (Graph.stamps B A hn f P.t₁)

def costAt (k : ℕ) (T : Twin P Q) (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (C : ℝ) (I : Full n) (M m : ℕ) :=
  startCost B.T A.A C n w.R k * (base D C*A.A*Real.log n)^I.edgeSet.ncard *
    walkLn w.R I.edgeSet.ncard B.T * (((n:ℝ)^w.σ)⁻¹)^m *
      Real.sqrt (scoreAt k w B A T.size (l T) M I * scoreAt k w B A T.size (rgt T) M I)

namespace Two
variable (x : Two T D w A H Λ d M ε C k)
include x

theorem integral (ext : ∀ e ∈ I.edgeSet, outer H e)
    (con : I.Connected) (ne : (Set.toFinite I.edgeSet).toFinset.Nonempty)
    (rank : graphNullity I.spanningCoe ≤ w.R)
    (sz : (Set.toFinite I.edgeSet).toFinset.card ≤ 200 * blockCount n)
    (b₀ m₁ : ℕ) :
    (∑' j, ∑ W ∈ AdmissibleWalks ⊤ I (regular T B w A) m₁ b₀ j,
      walkWeight T.kE (duration P Q) W) ≤
    ENNReal.ofReal (costAt k T D w A C I b₀ m₁) := by
  have h3 : 3 ≤ (n:ℝ) := by exact_mod_cast T.size
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have np := zero_lt_one.trans_le h1
  have cp := zero_lt_one.trans_le x.pair.secant.one
  have cap := Real.rpow_pos_of_pos np A.ζ
  let U := ringSet B A (l T) I
  let V := ringSet B A (rgt T) I
  let E := (Set.toFinite I.edgeSet).toFinset
  have a := x.lft.source rank
  have b := x.rht.source rank
  have ca : U.card ≤ w.R * k := a.count
  have cb : V.card ≤ w.R * k := b.count
  have addU (e) : e ∈ U ∨ e ∈ V → e ∈ U ∪ V := Finset.mem_union.mpr
  let _ : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have c : (U ∪ V).card ≤ 2*w.R*k := by
    rw [mul_assoc,two_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add ca cb)
  have ra := (embed_rank con).trans rank
  unfold graphNullity at ra
  rw [coe_edgeSet_ncard,card_connectedComponent_eq_one_iff.mpr con.coe,Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (Set.toFinite I.edgeSet),
    Set.ncard_eq_toFinset_card _ (Set.toFinite I.verts)] at ra
  obtain ⟨bin,mono,_⟩ := bin_law B.hT h3
  have ap := x.pair.left.data
  have bp := x.pair.right.data
  have ha := Centres.stamp_sum ap T.size (l T)
  have hb := Centres.stamp_sum bp T.size (rgt T)
  have ea := funext ha
  have eb := funext hb
  have h : ∀ e, 0 ≤ sums B A (l T) P.t₁ e := fun e => (Centres.sum_pos ap (l T) e).le
  have g : ∀ e, 0 ≤ sums B A (rgt T) Q.t₁ e := fun e => (Centres.sum_pos bp (rgt T) e).le
  have em (e) (u : e ∈ E) : e ∈ I.edgeSet := (Set.Finite.mem_toFinset _).mp u
  have sub : U ⊆ E := fun _ m => (Set.Finite.mem_toFinset _).mpr (inside m)
  have sub' : V ⊆ E := fun _ m => (Set.Finite.mem_toFinset _).mpr (inside m)
  obtain ⟨p,paid⟩ := x.pair.choose ext
  refine le_trans (walk_integral (G:=⊤) (C_mix:=mixed n) (C_star:=Exterior.cutoff w.R b₀ k)
    (M_cap:=(n:ℝ)^A.ζ) (T:=B.T) (s:=duration P Q) (N:=(n:ℝ)) (M:=b₀) (m₁:=m₁)
    (R:=w.R) (k':=k) (one_le_blockCount h3) I ne (regular T B w A)
    (x.pair.nonregular ext) (Nat.sub_le_iff_le_add'.mp ra) sz
    (Real.one_le_rpow h1 x.lft.history.z.le) T.ha ((min_le_left ..).trans ap.stop)
    h1 w.lower.le A.ap (log_pos_of_three_le h3) (zero_le_one.trans (Centres.uniformC_one D))
    (by unfold mixed; positivity) cp T.kE
    (Centres.measurable T) (Model.cells p) ?_ ?_ (wordBin B.T h3) bin
    (fun _ _ _ _ le => mono le) _ _ (Centres.stamp_nn B A T.size (l T))
    (Centres.stamp_nn B A T.size (rgt T)) U V sub sub' c le_rfl
    (Lag.multiplier B A (l T)) (Lag.multiplier B A (rgt T)) ?_ ?_ ?_ ?_) ?_
  · intro e he he'
    rw [Model.extra_eq]
    exact (paid e (em e he)).small he'
  · intro e he _
    rw [Model.extra_eq]
    exact (paid e (em e he)).cost
  · intro t _
    rw [ea]
    exact Lag.kept h cap (Lag.payment (H:=I) a) t
  · intro t _
    rw [eb]
    exact Lag.kept g cap (Lag.payment (H:=I) b) t
  · intro e he
    rw [ha,hb]
    exact x.widthMix ext p paid (addU e (Finset.mem_union.mp he))
  · intro e he j
    have m := (Finset.mem_sdiff.mp he).1
    rw [Model.keep_eq]
    exact (paid e (em e m)).bins j
  · rw [ea,eb,← Set.ncard_eq_toFinset_card I.edgeSet (Set.toFinite _)]
    exact le_rfl

end Two

end
end CoulombR12.WordBounds
